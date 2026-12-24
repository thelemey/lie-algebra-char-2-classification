#!/usr/bin/env python3
"""Check only the integer implications in note 31."""
if not __debug__:
    raise RuntimeError("Run without -O")

def possibilities():
    for r in (2,4,8):
        for t in range(1, r//2+1):
            for s in range(0,t+1,2):
                k=r-2*t+2*s
                div=2**(k//2)
                if (2*t)%div==0 and (2*s)%div==0:
                    yield r,t,s,k,2**(r//2-1)

if __name__=="__main__":
    data=list(possibilities())
    print("r t s r' divisor_of_d")
    for row in data:
        print(*row)
    assert len(data)==8
    assert [(r,t,s) for r,t,s,k,m in data if s]==[(4,2,2),(8,4,2)]
