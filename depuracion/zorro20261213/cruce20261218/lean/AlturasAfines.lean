import ColoresAltos

/-!
  Para comparar pendientes diferentes se incluye el exponente inicial en
  el peso. Fuera de tres familias de excepciones de suma finita, todas
  las partículas de una lista fija son rápidas y producen como máximo
  dos estados. Si hay dos, sus alturas están arbitrariamente separadas.
-/
namespace Franja
open Finset Auditoria Fibras Salidas Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
variable {m k x B : ℕ} {p q : Pt}

theorem domina (hk : 2^k ≤ x) (hb : p.2 ≤ x)
    (h : (walk k x p).1 + B < (walk k x q).1) :
    3^B*iterar k (lift p x) < iterar k (lift q x) := by
  rw [←(fisica k x p).2,←(fisica k x q).2] at h
  have hw := CuatroImpares.cota_peso k (lift p x)
  have he : k = Reinicios.peso k (lift p x) + (k-Reinicios.peso k (lift p x)) := by omega
  have hl : lift p x + 2^(k-Reinicios.peso k (lift p x)) ≤ 3^p.1*(3*x) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k (Reinicios.peso k (lift p x)))
    have := Nat.le_mul_of_pos_left x (by positivity : 0<3^p.1)
    have heq : lift p x = p.2+3^p.1*x := rfl
    rw [mul_left_comm]
    omega
  have h2 : 2^k*iterar k (lift p x) < 3^Reinicios.peso k (lift p x)*(3^p.1*(3*x)) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (by omega : iterar k (lift p x) < iterar k (lift p x)+1) (by positivity))
      ((RedondeoSeis.cota he).trans (Nat.mul_le_mul_left _ hl))
  have h3 : 3^(p.1+Reinicios.peso k (lift p x)+B+1) ≤ 3^(q.1+Reinicios.peso k (lift q x)) :=
    Nat.pow_le_pow_right (by decide) h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  rw [mul_left_comm]
  refine (Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0<3^B)).trans_le ?_
  refine le_trans ?_ (Precio.inferior k (lift q x))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show 3^q.1*x ≤ lift q x from Nat.le_add_left ..))
  conv_rhs => rw [← mul_assoc,mul_comm (3^Reinicios.peso k (lift q x)) _,←pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right x h3)
  rw [pow_succ,pow_add,pow_add]
  exact le_of_eq (by ac_rfl)

def Disjuntas (B k x : ℕ) (p q : Pt) :=
  (walk k x p).1+B < (walk k x q).1 ∧
  3^B*iterar k (lift p x) < iterar k (lift q x)

def Lejanas (B k x : ℕ) (p q : Pt) :=
  Disjuntas B k x p q ∨ Disjuntas B k x q p

theorem separa (hk : 2^k ≤ x) (hp : p.2 ≤ x) (hq : q.2 ≤ x)
    (h : B < gap (walk k x p) (walk k x q)) : Lejanas B k x p q := by
  unfold gap Nat.dist at h
  by_cases e : (walk k x p).1+B < (walk k x q).1
  · exact .inl ⟨e,domina hk hp e⟩
  have t : (walk k x q).1+B < (walk k x p).1 := by omega
  exact .inr ⟨t,domina hk hq t⟩

def Aspecto (s : Finset Pt) (m B x : ℕ) :=
  let k := plazo m x
  dos s k x ∧ (∀ p ∈ s, Rapido (lift p x)) ∧
    ∀ p ∈ s, ∀ q ∈ s, juntas k x p q ∨ Lejanas B k x p q

theorem mala_pareja (hm : 0<m) (B : ℕ) (p q : Pt) :
    Summable (costeQ (fun x => let k := plazo m x
      ¬(juntas k x p q ∨ Lejanas B k x p q))) := by
  refine suma_subconjunto ?_ (serie_union (finito (1+p.2+q.2)) (acotadas hm B p q))
  intro x h
  rcases lt_or_ge x (1+p.2+q.2) with hx|hx
  · exact .inl hx
  right
  exact ⟨fun e => h (.inl e),le_of_not_gt fun hg =>
    h (.inr (separa (cabe (by omega) m) (by omega) (by omega) hg))⟩

theorem excepciones (hm : 0<m) (B : ℕ) (s : Finset Pt) :
    Summable (costeQ (fun x => ¬ Aspecto s m B x)) := by
  refine suma_subconjunto ?_ (serie_union (dos_estados hm s) (serie_union (lentas s)
    (finita s (fun p => finita s (fun q => mala_pareja hm B p q)))))
  intro x h
  by_cases hd : dos s (plazo m x) x
  · by_cases hr : ∀ p ∈ s, Rapido (lift p x)
    · right; right
      by_contra he
      refine h ⟨hd,hr,fun p hp q hq => ?_⟩
      by_contra ht
      exact he ⟨p,hp,q,hq,ht⟩
    exact .inr (.inl hr)
  exact .inl hd

#print axioms domina
#print axioms separa
#print axioms mala_pareja
#print axioms excepciones
end Franja
