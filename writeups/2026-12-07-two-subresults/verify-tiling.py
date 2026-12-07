corners = [(11,15),(16,0),(8,13),(8,16),(12,15),(11,9),(11,2),(0,13),(18,0),(17,9),(0,2)]
cells = [(x+i,y+j) for s,(x,y) in enumerate(corners,1) for i in range(s) for j in range(s)]
shape = set(cells)
assert len(cells) == len(shape) == 506
seen = {cells[0]}
queue = [cells[0]]
while queue:
    x,y = queue.pop()
    for p in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]:
        if p in shape and p not in seen:
            seen.add(p)
            queue.append(p)
assert seen == shape
rotated = [(24-x,39-y) for x,y in cells]
assert sorted((2*x+27*y)%1012 for x,y in cells+rotated) == list(range(1012))
print("506 distinct connected patch cells; all 1012 period classes covered exactly once")
