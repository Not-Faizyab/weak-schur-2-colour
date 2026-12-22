# Pilot experiments

These files led to the theorem but are not needed for it. They are kept for the record.

They were written for the first guess, W(k) = (k^3+4k^2-5k+2)/2 for every k >= 5. That guess is right for k <= 19 and **false from k = 20 on**.

Run them from inside this folder.

| File | What it does |
|---|---|
| `look.py k N secs` | second exhaustive search, sharing no code with `../w2b.cpp`; confirms W(8) = 365 and W(9) = 505 |
| `part.py 10 p` | the same search for k = 10, split into parts p = 0..15; together they confirm W(10) = 676 |
| `leaf.py k` | counts the cases when splitting on 2, 3, 4, ... in order |
| `lemma2.py k secs`, `exc.py k secs` | how often forced moves alone settle a colouring, and the exceptions |
| `lazy.py k N secs` | SAT check straight from the definition (needs `python-sat`); finishes for k = 4, 5, 6 |
