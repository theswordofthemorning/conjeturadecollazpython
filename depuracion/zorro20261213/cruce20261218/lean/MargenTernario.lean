import AjusteTrit

/-!
  Cada marca añade una cifra de precisión que compensa el nuevo
  factor 3. Las dos posiciones admisibles cambian el residuo auxiliar.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

/-- Dos módulos, igual fecha y peso para todas las extensiones de una clase. -/
def Margen (m j D r x : ℕ) : Prop :=
  ∀ y, y ≡ x [MOD m] → y ≡ x [MOD 3^(j+1)] →
    ∃ w : BWord, w.length=D ∧ ones w=r ∧
      numerator w ≡ y [MOD m] ∧ numerator w ≡ y [MOD 3^(r+(j+1))]

theorem iniciar (m j : ℕ) : Margen m j 0 0 0 := by
  intro y hm hj
  exact ⟨[],rfl,rfl,hm.symm,by simpa only [zero_add,numerator] using hj.symm⟩

theorem ceros (n : ℕ) : numerator (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,numerator,ih]

theorem peso_ceros (n : ℕ) : List.count true (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

theorem una_marca (hd : d<L) : ∃ w : BWord, w.length=L ∧ ones w=1 ∧ numerator w=2^d := by
  refine ⟨List.replicate (L-(d+1)) false ++ (true :: List.replicate d false),?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_replicate];omega
  · simp [ones,peso_ceros]
  rw [Joined.append_value,ceros,numerator,ceros,List.length_replicate]
  simp [ones,peso_ceros]

structure Espacio (m j t L : ℕ) : Prop where
  positivo : 0<m
  dos : Nat.Coprime 2 m
  periodo : 0<t
  bajo : ¬3^(j+1) ∣ t
  vuelta : 2^t ≡ 1 [MOD m]
  cabe : Nat.lcm (2*3^(j+1)) t≤L
  lateral : 2^L ≡ 1 [MOD m]
  centro : 2^L ≡ 1 [MOD 3^(j+1)]

theorem operar (h : Espacio m j t L) (hd : d≤1) (ha : Margen m j D r x) :
    Margen m j (D+L) (r+1) (x+3^r*2^d) := by
  intro y hm hj
  have hm0 := h.positivo
  have hp : Nat.Coprime (2^L) (m*3^(r+(j+1))) :=
    (h.dos.mul_right ((show Nat.Coprime 2 3 by decide).pow_right _)).pow_left L
  obtain ⟨z,hz⟩ := lineal (by positivity) hp (3^r*2^d) y
  have hz1 := hz.of_mul_right _
  have hz2 := hz.of_mul_left _
  have h1 : z ≡ x [MOD m] := by
    have he := Nat.ModEq.add_right_cancel' _ (hz1.trans hm)
    simpa only [one_mul] using ((h.lateral.symm.mul_right z).trans he)
  have h2 : z ≡ x [MOD 3^(j+1)] := by
    have hs := (hz2.of_dvd (pow_dvd_pow _ (by omega))).trans hj
    have he := Nat.ModEq.add_right_cancel' _ hs
    simpa only [one_mul] using ((h.centro.symm.mul_right z).trans he)
  obtain ⟨w,hw,ho,hu,hv⟩ := ha z h1 h2
  have he := (((hv.mul_left (2^L)).add_right (3^r*2^d)).trans hz2)
  obtain ⟨e,he',he1,he2⟩ := corrige h.periodo h.bajo h.vuelta he
  obtain ⟨v,hv,ho',hn⟩ := una_marca (show d+e<L by have := h.cabe;omega)
  refine ⟨w++v,by rw [List.length_append,hw,hv],by simp [ones] at ho ho' ⊢;omega,?_⟩
  rw [Joined.append_value,hv,ho,hn]
  exact ⟨((hu.mul_left _).add (he1.mul_left _)).trans hz1,he2⟩

#print axioms iniciar
#print axioms ceros
#print axioms peso_ceros
#print axioms una_marca
#print axioms operar
end
end Destino
