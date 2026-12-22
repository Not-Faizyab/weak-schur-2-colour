// Lists all 2-colourings of 1..N without a solution (1 has colour 0):  ./count k N secs   e.g. ./count 8 364 60
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <vector>
using namespace std; const int M=3072; typedef bitset<M> B;
int k,N; unsigned long long nodes=0; double lim; auto t0=chrono::steady_clock::now();
struct S{B r[2][18]; B a[2]; B forb[2];};
double el(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
B mask;
bool add(S&s,int c,int x){ // returns false on conflict
  if(s.a[c][x])return true; if(s.a[1-c][x]||s.forb[c][x])return false;
  for(int j=k;j>=1;j--) s.r[c][j]|=(s.r[c][j-1]<<x)&mask;
  s.a[c].set(x); return (s.a[c]&s.r[c][k]).none();}
bool prop(S&s){ for(;;){ bool ch=false;
  for(int c=0;c<2;c++){ B f=s.r[c][k]; const B&q=s.r[c][k-1]; 
    // x forbidden in c if x = y - (sum of k-1 distinct coloured), x uncoloured
    for(int y=s.a[c]._Find_first();y<M;y=s.a[c]._Find_next(y)) if(y>k*(k-1)/2) 
      for(int z=q._Find_first();z<y;z=q._Find_next(z)) f.set(y-z);
    f&=mask; f&=~s.a[c]; s.forb[c]|=f; }
  B u=mask&~s.a[0]&~s.a[1]; if((u&s.forb[0]&s.forb[1]).any())return false;
  for(int c=0;c<2;c++){ B g=u&s.forb[1-c]; for(int x=g._Find_first();x<M;x=g._Find_next(x)){ if(!add(s,c,x))return false; ch=true; } }
  if(!ch)return true; } }
int sat; vector<int> sol; long cnt=0;
bool dfs(S&s,int c,int x){ if((++nodes&255)==0&&el()>lim){sat=-1;return true;}
  if(c>=0){ if(!add(s,c,x))return false; } if(!prop(s))return false;
  B u=mask&~s.a[0]&~s.a[1]; int v=u._Find_first(); if(v>=M){cnt++;printf("  k=%d N=%d:",k,N);int l=1;for(int i=2;i<=N+1;i++) if(i==N+1||s.a[1][i]!=s.a[1][i-1]){printf(" %d:%d-%d",(int)s.a[1][l],l,i-1);l=i;}puts("");return false;}
  for(int d=0;d<2;d++){ S*t=new S(s); bool r=dfs(*t,d,v); delete t; if(r)return true; } return false;}
int main(int c,char**v){k=atoi(v[1]);N=atoi(v[2]);lim=atof(v[3]);for(int i=1;i<=N;i++)mask.set(i);
  S*s=new S(); s->r[0][0].set(0);s->r[1][0].set(0); B m0=mask; mask.set(0); sat=0; mask=m0; 
  dfs(*s,0,1); printf("k=%d N=%d colourings (1 has colour 0): %ld %s nodes=%llu %.1fs",k,N,cnt,sat==1?"COLOURABLE":sat==0?"NONE":"timeout",nodes,el());
  if(sat==1){ // run-length and brute check
    printf(" runs:"); int l=1; for(int i=1;i<=N;i++) if(i==N||sol[i]!=sol[i-1]){printf(" %d:%d-%d",sol[i-1],l,i);l=i+1;}
    bool ok=true; for(int q=0;q<2;q++){ vector<B> r(k+1); r[0].set(0); for(int i=1;i<=N;i++) if(sol[i-1]==q){ if(r[k][i])ok=false; for(int j=k;j>=1;j--) r[j]|=r[j-1]<<i; } } printf(" check=%s",ok?"ok":"BAD"); }
  puts("");}
