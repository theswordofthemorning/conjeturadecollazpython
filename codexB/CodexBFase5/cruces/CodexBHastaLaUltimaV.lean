import CodexBCadenasDeVeintisiete

/- Codex B · Se puede imponer exactamente el último padre,
   con cualquier cantidad de tritos prefijados en el primero. -/
namespace CodexBHastaLaUltimaV
open Salidas (T iterar)
open Reinicios (alzar peso)
open CodexBArranque (P Padre traslada)
open CodexBAjusteEnlace (Enlace rectangulo compone)
open CodexBCadenasDeVeintisiete (PadreW ultimo pasa fin exacta realiza)
open CodexBResiduoTrazo (avanza tamano)
open CodexBCincoPuertas (ancho)
open CodexBNudoDeV (dentro)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s d u k h b m x : ℕ} {R : ℕ → ℕ → Prop}

theorem para (p : Padre r) : ∃ u<2^11, ∀ n, fin (P r (u+2^11*n)) := by
  have t : iterar 16 r<3^(2+peso 16 r) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 r p).2
  obtain ⟨u,l,v,_,e⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 r) 11
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) t (by decide : 0<2^11)
  refine ⟨u,l,?_⟩
  -- En la fecha 16 se fuerza un múltiplo de 2048.
  intro n
  have a : iterar 16 (P r (u+2^11*n))=2^11*(v+3^(2+peso 16 r)*n) := by
    rw [(show iterar 16 (P r (u+2^11*n))=_ from (avanza r 16 2 (u+2^11*n)).1),
      mul_add (3^_),←add_assoc,e,zero_add]
    ring
  rintro ⟨z,g⟩
  have f := g.impares
  rw [show 27=16+11 by rfl,Cota.sumaPeso,traslada _ le_rfl,a,
    (CodexBPaso.quitar_pares _ _).2] at f
  have j := (ancho (dentro p 0)).2
  omega

theorem conserva (p : Enlace r s k h R) (a : b<3^m) :
    ∃ i<2^k*3^m, i%3^m=b ∧ ∃ j<3^(h+m), ∀ n,
      R (P r (i+2^k*3^m*n)) (P s (j+3^(h+m)*n)) := by
  obtain ⟨u,l,v,g,t⟩ := p
  obtain ⟨q,d,j,_,e⟩ := rectangulo (Nat.Coprime.pow k m (by decide : Nat.Coprime 2 3))
    (by positivity) (by positivity) l a
  refine ⟨u+2^k*q,?_,by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a],v+3^h*q,?_,?_⟩
  · have w := Nat.mul_le_mul_left (2^k) d
    rw [Nat.mul_succ] at w;omega
  · have w := Nat.mul_le_mul_left (3^h) d
    rw [Nat.mul_succ] at w;rw [pow_add];omega
  intro n
  simpa only [mul_add,←mul_assoc,←add_assoc,pow_add] using t (q+3^m*n)

theorem completa (r : PadreW) (L : List PadreW) :
    ∃ i<2^(27*L.length+11), ∃ j<3^(17*L.length)*2^11, ∀ n,
    exacta L (P r.val (i+2^(27*L.length+11)*n)) (P (ultimo r L).val (j+3^(17*L.length)*2^11*n)) := by
  obtain ⟨u,a,v,g,t⟩ := realiza r L
  obtain ⟨w,b,f⟩ := para (ultimo r L).property
  obtain ⟨q,l,z,_,e⟩ := rectangulo (Nat.Coprime.pow (17*L.length) 11 (by decide : Nat.Coprime 3 2))
    (by positivity) (by positivity) g b
  refine ⟨u+2^(27*L.length)*q,?_,v+3^(17*L.length)*q,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2^(27*L.length)) l
    rw [Nat.mul_succ] at h;rw [pow_add];omega
  · have h := Nat.mul_le_mul_left (3^(17*L.length)) l
    rw [Nat.mul_succ] at h;omega
  intro n
  refine ⟨?_,?_⟩
  · rw [show u+2^(27*L.length)*q+2^(27*L.length+11)*n=
          u+2^(27*L.length)*(q+2^11*n) by rw [pow_add];ring,
        show v+3^(17*L.length)*q+3^(17*L.length)*2^11*n=
          v+3^(17*L.length)*(q+2^11*n) by ring]
    exact t _
  · rw [e,mul_comm (3^_) (2^11),mul_assoc,add_assoc,←mul_add]
    exact f _

theorem cualquier_lista (r : PadreW) (L : List PadreW) (a : b<3^m) :
    ∃ i<2^(27*L.length+11)*3^m, i%3^m=b ∧ ∃ j<3^(17*L.length+m)*2^11, ∀ n,
      exacta L (P r.val (i+2^(27*L.length+11)*3^m*n))
               (P (ultimo r L).val (j+3^(17*L.length+m)*2^11*n)) := by
  obtain ⟨u,l,v,g,t⟩ := completa r L
  obtain ⟨q,d,j,_,e⟩ := rectangulo (Nat.Coprime.pow (27*L.length+11) m
    (by decide : Nat.Coprime 2 3)) (by positivity) (by positivity) l a
  refine ⟨u+2^(27*L.length+11)*q,?_,by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a],
    v+3^(17*L.length)*2^11*q,?_,?_⟩
  · have w := Nat.mul_le_mul_left (2^(27*L.length+11)) d
    rw [Nat.mul_succ] at w;omega
  · have w := Nat.mul_le_mul_left (3^(17*L.length)*2^11) d
    rw [Nat.mul_succ] at w;rw [pow_add 3,mul_right_comm (3^_) (3^m)]; omega
  intro n
  rw [pow_add 3,mul_right_comm (3^_) (3^m)]
  simpa only [mul_add,←mul_assoc,←add_assoc,pow_add] using t (q+3^m*n)

end CodexBHastaLaUltimaV
#print axioms CodexBHastaLaUltimaV.para
#print axioms CodexBHastaLaUltimaV.completa
#print axioms CodexBHastaLaUltimaV.conserva
#print axioms CodexBHastaLaUltimaV.cualquier_lista
