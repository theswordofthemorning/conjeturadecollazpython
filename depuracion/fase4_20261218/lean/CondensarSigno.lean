import UnSigno

/- Comprobación local de los dos autómatas. Se admite cualquier combinación
   de las dos prohibiciones añadidas al leer un impar. Una transición que
   incumple el control directo o el del hijo elegido se elimina en ambos. -/
namespace CondensarSigno

-- u indica resto 1. La entrada 10 y el resultado 3 significan rechazo.
def valido (u : Bool) (f : Nat) : Bool :=
  f < 10 && (f/2 == 0 || (u && f/2 ≥ 3) || (!u && f/2 ≤ 2))

def marca (f : Nat) : Nat :=
  if f≥10 then 3 else
  let m:=f/2
  let a:=if m=0 then 0 else if m≤2 then m else m-2
  if f%2=0 then a else if a=2 then 3 else 1

def antes (u : Bool) (f : Nat) (p impar bajo alto : Bool) : Nat :=
  if f≥10 then 10 else
  let m:=f/2
  let exige:=f%2 == 1 || p
  let q:=(exige && !u).toNat
  let nuevo:=
    if impar then
      let a:=m == 1 || bajo
      let b:=m == 2 || alto
      if m == 4 || (a && b) then 10 else q+2*a.toNat+4*b.toNat
    else
      if (exige && u) || m == 3 then 10
      else if m == 1 || m == 2 then q+2*(m+2) else q
  if nuevo == 5 || nuevo == 9 then 10 else nuevo

def ahora (u : Bool) (c : Nat) (p impar bajo alto : Bool) : Nat :=
  let a:=c ||| p.toNat
  if a == 3 || (u && (a &&& (1+impar.toNat)) != 0) then 3
  else (if u then 0 else a) ||| (if impar then bajo.toNat+2*alto.toNat else 0)

def sale (u : Bool) (f : Nat) (p i a b : Bool) : Bool :=
  let t:=antes u f p i a b
  (t == 10 || valido (!i && !u) t) && marca t == ahora u (marca f) p i a b

set_option maxHeartbeats 0 in
theorem conmuta (u : Bool) (f : Nat) (p i a b : Bool)
    (h : valido u f) (v : marca f≠3) : sale u f p i a b := by
  have e : ∀ n<10, ∀ x y z r s : Bool,
      valido x n → marca n≠3 → sale x n y z r s := by decide +kernel
  exact e f (by unfold valido at h; simp at h; omega) u p i a b h v

#print axioms conmuta
end CondensarSigno
