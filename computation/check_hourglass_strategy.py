"""Check the 6-colour hourglass strategy in hourglass_strategy_6_colours.json on every proper colouring."""
import itertools, json
d = json.load(open('hourglass_strategy_6_colours.json'))
q, E, tab = d['q'], [tuple(e) for e in d['edges']], d['tables']
nb = [sorted(u for u in range(5) if (u, v) in E or (v, u) in E) for v in range(5)]
def guess(v, col):
    i = 0
    for u in nb[v]:
        i = i * q + col[u]
    return tab[v][i]
total = losing = 0
for col in itertools.product(range(q), repeat=5):
    if any(col[a] == col[b] for a, b in E):
        continue
    total += 1
    if not any(guess(v, col) == col[v] for v in range(5)):
        losing += 1
print('proper colourings:', total, 'losing:', losing)
