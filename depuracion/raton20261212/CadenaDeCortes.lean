/- Sumas con coeficientes de signo arbitrario. El insumo diofántico se declara como hipótesis. -/
namespace CadenaDeCortes

structure Termino where
  t : Nat
  q : Nat
  a : Int

def valor (z : Termino) : Int := (2:Int)^z.t * 3^z.q * z.a
def factor (z : Termino) := max 1 z.a.natAbs
def precio (xs : List Termino) := (xs.map factor).prod
def suma (xs : List Termino) := (xs.map valor).sum

def Irreducible (xs : List Termino) :=
  ∀ ys, ys.Sublist xs → suma ys=suma xs → xs.length ≤ ys.length

/-- Consecuencia del teorema 2 de Evertse con S={∞,2,3}, T={2}, ε=1/r. -/
def Estimacion (R r K : Nat) :=
  0<K ∧ ∀ (z : Termino) (zs : List Termino) (H b : Nat),
    (z::zs).length ≤ R → Irreducible (z::zs) → suma (z::zs)≠0 →
    (∀ x ∈ z::zs, (valor x).natAbs ≤ H) → (2:Int)^b ∣ suma (z::zs) →
    2^(r*b) ≤ K*H*(2^z.t*precio (z::zs))^r

def Enlace (xs : List Termino) (j : Nat) :=
  (xs=[] → j=0) ∧ (xs≠[] → suma xs≠0 ∧ (2:Int)^j ∣ suma xs)

def Cadena (xs : List Termino) (j : Nat) :=
  Enlace xs j ∧ ∀ as z bs, xs=as++z::bs → Enlace as z.t

theorem recortar {xs as bs : List Termino} {j : Nat} {z : Termino}
    (hc : Cadena xs j) (he : xs=as++z::bs) : Cadena as z.t := by
  refine ⟨hc.2 as z bs he,?_⟩
  intro cs y ds hs
  exact hc.2 cs y (ds++z::bs) (by rw [he,hs,List.append_assoc]; rfl)

theorem reducir (xs : List Termino) :
    ∃ ys, ys.Sublist xs ∧ suma ys = suma xs ∧ Irreducible ys := by
  suffices h : ∀ m, ∀ xs : List Termino, xs.length=m →
      ∃ ys, ys.Sublist xs ∧ suma ys=suma xs ∧ Irreducible ys from h _ xs rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs hx
    by_cases he : Irreducible xs
    · exact ⟨xs,List.Sublist.refl _,rfl,he⟩
    have h : ∃ ys, ys.Sublist xs ∧ suma ys=suma xs ∧ ys.length<xs.length := by
      apply Classical.byContradiction
      intro hn
      apply he
      intro ys hs hu
      exact Nat.le_of_not_gt (fun ht => hn ⟨ys,hs,hu,ht⟩)
    obtain ⟨ys,hs,hu,ht⟩ := h
    obtain ⟨zs,hz,hd,ha⟩ := ih ys.length (by omega) ys rfl
    exact ⟨zs,hz.trans hs,hd.trans hu,ha⟩

theorem separar {xs zs : List Termino} {z : Termino} (h : (z::zs).Sublist xs) :
    ∃ as bs, xs=as++z::bs ∧ zs.Sublist bs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | cons _ h =>
      obtain ⟨as,bs,he,hs⟩ := ih h
      exact ⟨x::as,bs,by rw [he]; rfl,hs⟩
    | cons_cons _ h => exact ⟨[],xs,rfl,h⟩

theorem precio_mono {xs ys : List Termino} (h : xs.Sublist ys) :
    precio xs ≤ precio ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [precio,List.map_cons,List.prod_cons] at *
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by unfold factor; omega))
  | cons_cons a _ ih =>
    simp only [precio,List.map_cons,List.prod_cons] at *
    exact Nat.mul_le_mul_left _ ih

theorem combinar {r b t k l p q u : Nat}
    (h : 2^(r*b) ≤ k*(2^t*q)^r)
    (hi : 2^(r*t) ≤ k^l*p^r) (hp : p*q≤u) :
    2^(r*b) ≤ k^(l+1)*u^r := by
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t r] at h
  have ht := Nat.le_trans h (Nat.mul_le_mul_left k (Nat.mul_le_mul_right (q^r) hi))
  rw [Nat.mul_assoc (k^l), ← Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_succ'] at ht
  exact Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp r))

theorem propagar {R r K H : Nat} (he : Estimacion R r K) (hh : 0<H)
    {xs : List Termino} {j : Nat} (hc : Cadena xs j) (hr : xs.length ≤ R)
    (hv : ∀ z ∈ xs, (valor z).natAbs ≤ H) :
    2^(r*j) ≤ (K*H)^xs.length*(precio xs)^r := by
  suffices h : ∀ m, ∀ (xs : List Termino) (j : Nat), xs.length=m →
      Cadena xs j → xs.length≤R → (∀ z ∈ xs, (valor z).natAbs ≤ H) →
      2^(r*j) ≤ (K*H)^xs.length*(precio xs)^r from h _ xs j rfl hc hr hv
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs j hm hxs hR hH
    by_cases hz : xs=[]
    · rw [hxs.1.1 hz,hz]
      simp [precio]
    obtain ⟨h₀,hd⟩ := hxs.1.2 hz
    obtain ⟨ys,hs,hy,hu⟩ := reducir xs
    cases ys with
    | nil => exact False.elim (h₀ hy.symm)
    | cons z zs =>
      have ha := he.2 z zs H j (Nat.le_trans hs.length_le hR) hu (by rw [hy]; exact h₀)
        (fun a h => hH a (hs.subset h)) (by rw [hy]; exact hd)
      obtain ⟨as,bs,hb,ht⟩ := separar hs
      have hl : xs.length=as.length+(bs.length+1) := by rw [hb]; simp
      have hi := ih as.length (by omega) as z.t rfl (recortar hxs hb)
        (by omega) (fun a h => hH a (by rw [hb]; exact List.mem_append.mpr (Or.inl h)))
      have hp : precio as*precio (z::zs) ≤ precio xs := by
        rw [hb]
        have hf : precio (as++z::bs)=precio as*precio (z::bs) := by
          simp only [precio,List.map_append,List.prod_append]
        rw [hf]
        exact Nat.mul_le_mul_left _ (precio_mono (ht.cons_cons z))
      exact Nat.le_trans (combinar ha hi hp) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.mul_pos he.1 hh) (by omega)))

#print axioms reducir
#print axioms propagar
end CadenaDeCortes
