import CodexBTestUves

/- Codex B · Los dos tipos de V dan un mínimo común, monótono.
   Si Collatz falla, el límite es exactamente el menor contraejemplo,
   con independencia de que repita o escape. -/
namespace CodexBMenorContraejemplo
open Salidas CodexBTestUves CodexBMinimoFranja CodexBLecturaUves
open IgualdadIdentitaria
variable {k d x y m : ℕ}

theorem hay (k : ℕ) : ∃ x, Pendiente k x := by
  refine ⟨2^k,by positivity,?_⟩
  cases v : 2^k <;> simp [verifica]

def M (k : ℕ) := Nat.find (hay k)

theorem dato (k : ℕ) : Pendiente k (M k) := Nat.find_spec (hay k)

theorem cota (v : Pendiente k x) : M k≤x := Nat.find_min' (hay k) v

theorem frontera (h : 2≤k) : M k≤minimo k :=
  cota ((exacto h).mpr (.inl (CodexBMinimoFranja.dato _)))

theorem interior (h : 2≤k) : M k<2^k :=
  (frontera h).trans_lt (CodexBMinimoFranja.interior (by omega))

theorem monotona (h : 2≤k) (l : k≤d) : M k≤M d := by
  apply cota
  rw [exacto h]
  rcases (exacto (h.trans l)).mp (dato d) with ⟨p,i,t⟩|r
  · exact .inl ⟨p,i,(Nat.pow_le_pow_right (by decide) l).trans t⟩
  exact .inr r

theorem minimo_V (h : 2≤k) :
    0<M k ∧ M k<2^k ∧ (Afuera k (M k) ∨ Adentro k (M k)) ∧
    ∀ x, 0<x → x<2^k → (Afuera k x ∨ Adentro k x) → M k≤x := by
  have p := (dato k).1
  exact ⟨p,interior h,(uves h p (interior h)).mp (dato _),
    fun _ q l v=>cota ((uves h q l).mpr v)⟩

def Menor (x : ℕ) :=
  0<x ∧ ¬LlegaA1 x ∧ ∀ y, 0<y → ¬LlegaA1 y → x≤y

theorem recorte (h : 2≤k) (u : Menor m) : M k=min (minimo k) m := by
  have l := frontera h
  have r := cota ((exacto h).mpr (.inr ⟨u.1,u.2.1⟩))
  rcases (exacto h).mp (dato _) with p|⟨a,b⟩
  · have := CodexBMinimoFranja.cota p;omega
  have := u.2.2 _ a b
  omega

theorem acotado (p : LlegaA1 x) : ∃ K, ∀ k≥K, ¬LlegaAlto k x := by
  have h := (CodexBEntrada.clase ((llega_a_1_iff _).mp p)).mpr
    (show CodexBEntrada.Repite 1 from ⟨0,1,rfl⟩)
  obtain ⟨a,i,v⟩ := h
  obtain ⟨R,t⟩ := CodexBFijo.cota_orbita x v (by omega)
  refine ⟨R,?_⟩
  rintro k l ⟨_,j,e⟩
  exact (t j).not_ge ((l.trans Nat.lt_two_pow_self.le).trans e)

theorem sube (H : ∀ x, 0<x → x≤m → LlegaA1 x) :
    ∃ K, ∀ k≥K, m<M k := by
  induction m with
  | zero => exact ⟨0,fun k _=>(dato k).1⟩
  | succ m ih =>
    obtain ⟨A,e⟩ := ih (fun x p l=>H x p (by omega))
    have u := H (m+1) (by omega) le_rfl
    obtain ⟨B,r⟩ := acotado u
    refine ⟨A+B+2,?_⟩
    intro k l
    have q := e k (by omega)
    by_contra! v
    have t := (exacto (by omega : 2≤k)).mp (dato _)
    rw [show M k=m+1 by omega] at t
    exact t.elim (r k (by omega)) (fun p=>p.2 u)

theorem fija (x : ℕ) : (∃ K, ∀ k≥K, M k=x) ↔ Menor x := by
  constructor
  · rintro ⟨K,f⟩
    have p := (dato K).1
    rw [f K le_rfl] at p
    refine ⟨p,?_,?_⟩
    · intro q
      obtain ⟨B,e⟩ := acotado q
      let k := K+B+2
      have h := (exacto (by omega : 2≤k)).mp (dato _)
      rw [f k (by omega)] at h
      exact h.elim (e k (by omega)) (fun u=>u.2 q)
    intro y l t
    rw [←f (K+2) (by omega)]
    exact cota ((exacto (by omega)).mpr (.inr ⟨l,t⟩))
  intro u
  obtain ⟨K,g⟩ := sube (m:=x-1) (by
    intro y a h
    by_contra v
    have := u.2.2 _ a v
    omega)
  refine ⟨K+2,?_⟩
  intro k l
  have w := g k (by omega)
  rw [recorte (by omega) u] at w ⊢
  omega

theorem criterio : Collatz ↔ ∀ B, ∃ K, ∀ k≥K, B<M k := by
  constructor
  · exact fun h _=>sube (fun x p _=>h x p)
  intro h x p
  obtain ⟨K,g⟩ := h x
  by_contra v
  exact (g (K+2) (by omega)).not_ge (cota ((exacto (by omega)).mpr (.inr ⟨p,v⟩)))

end CodexBMenorContraejemplo

#print axioms CodexBMenorContraejemplo.monotona
#print axioms CodexBMenorContraejemplo.minimo_V
#print axioms CodexBMenorContraejemplo.recorte
#print axioms CodexBMenorContraejemplo.fija
#print axioms CodexBMenorContraejemplo.criterio
