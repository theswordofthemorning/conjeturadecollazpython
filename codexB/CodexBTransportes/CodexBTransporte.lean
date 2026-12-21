import PrecioLibre

/- Codex B. Transporte de dos recorridos conservando sus palabras.
   La cota B cuenta pares en el visitante. Los tritos u son absolutos. -/
namespace CodexBTransporte
open Salidas Reinicios PrecioLibre

theorem alinear {j d x y : Nat} (a b : Nat) (h : iterar d y = iterar j x) :
    iterar d (y+2^d*b) = iterar j (x+2^j*a) ↔
      3^peso d y*b = 3^peso j x*a := by
  rw [(alzar d y b).1, (alzar j x a).1, h, Nat.add_right_inj]

theorem exceso {j d x y e : Nat} (h : iterar d y = iterar j x)
    (l : peso d y = peso j x+e) (a b : Nat) :
    iterar d (y+2^d*b) = iterar j (x+2^j*a) ↔ 3^e*b=a := by
  rw [alinear a b h,l,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_right_inj (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3)))

def conPares (j v u B x z : Nat) : Prop :=
  ∃ d y, iterar d y=z ∧ peso d y≤v+u ∧ d≤peso d y+B ∧ precio j v d (peso d y) x y

theorem paseDePares {j v u B x z : Nat} (h : conPares j v u B x z) :
    pase j v u x z := by
  obtain ⟨d,y,a,l,_,b⟩:=h
  exact ⟨d,y,a,l,b⟩

theorem conPares_clase (j v u B x z q : Nat) :
    conPares j v u B (x+2^j*(3^u*q)) (z+3^(v+u)*q) ↔ conPares j v u B x z := by
  constructor
  · rintro ⟨d,y,h,a,c,b⟩
    let s:=3^(v+u-peso d y)*q
    have e : 3^peso d y*s=3^(v+u)*q := by
      unfold s
      rw [←Nat.mul_assoc, ←Nat.pow_add, Nat.add_sub_of_le a]
    have l : 2^d*s≤y := by
      apply Nat.le_of_not_gt
      intro f
      have r:=FranjaPalabras.estricta d y s f
      rw [e,h] at r
      omega
    obtain ⟨t,tv⟩:=alzar d (y-2^d*s) s
    rw [Nat.sub_add_cancel l] at t tv
    rw [←tv,h,e] at t
    refine ⟨d,y-2^d*s,by omega, tv ▸ a, tv ▸ c,?_⟩
    rw [←tv,←traslada a q]
    change precio _ _ _ _ _ (y-2^d*s+2^d*s)
    rw [Nat.sub_add_cancel l]
    exact b
  rintro ⟨d,y,h,a,c,b⟩
  let s:=3^(v+u-peso d y)*q
  obtain ⟨t,tv⟩:=alzar d y s
  refine ⟨d,y+2^d*s,?_,by rwa [tv],by rwa [tv],?_⟩
  · rw [t,h]
    unfold s
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le a]
  rw [tv]
  exact (traslada a q).mpr b

theorem entrePadres (j B x q : Nat) :
    conPares j (peso j (x+2^j*q)) 0 B (x+2^j*q) (iterar j (x+2^j*q)) ↔
    conPares j (peso j x) 0 B x (iterar j x) := by
  rw [(alzar j x q).1,(alzar j x q).2]
  simpa only [Nat.add_zero, Nat.pow_zero, Nat.one_mul] using
    conPares_clase j (peso j x) 0 B x (iterar j x) q

theorem bits {x j q : Nat} :
    ∀ i<j, iterar i (x+2^j*q)%2 = iterar i x%2 := by
  intro i h
  obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [e,Nat.pow_add, Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,(alzar i x _).1,
      Nat.mul_left_comm (3^peso i x) 2]
  omega

theorem piloto (a : Nat) :
    let x:=212383+2^19*a
    let y:=143521+2*3^11*a
    0<y ∧ y<x ∧ iterar 19 x=215282+3^12*a ∧ iterar 1 y=iterar 19 x := by
  dsimp only
  have h:iterar 19 212383=215282 ∧ peso 19 212383=12 ∧
    iterar 1 143521=215282 ∧ peso 1 143521=1 := by decide +kernel
  rw [(alzar 19 212383 a).1,h.1,h.2.1,Nat.mul_assoc 2 (3^11)]
  have m:= (alzar 1 143521 (3^11*a)).1
  rw [h.2.2.1,h.2.2.2,←Nat.mul_assoc (3^1)] at m
  change iterar 1 (143521+2*(3^11*a))=215282+3^12*a at m
  exact ⟨by omega,by omega,rfl,m⟩

#print axioms alinear
#print axioms exceso
#print axioms conPares_clase
#print axioms entrePadres
#print axioms bits
#print axioms piloto
end CodexBTransporte
