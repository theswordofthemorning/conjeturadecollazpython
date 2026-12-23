import CodexBTransporteInverso

/- Codex B · El máximo se alcanza en una búsqueda finita.
   Si el máximo se inmoviliza definitivamente, y sólo entonces,
   hay una clase que no contiene al 1. -/
namespace CodexBMaximo
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBTransporteInverso
open IgualdadIdentitaria
variable {x y z d i j k v q : ℕ} {w r : ℚ}

def Cima (d : ℕ) (w : ℚ) : Prop :=
  (∃ y, 3≤y ∧ Factor d y=w) ∧ ∀ z, 3≤z → Factor d z≤w

theorem techo (d x : ℕ) : 2^d*(iterar d x+1) ≤ bruto d x+3^d := by
  induction d generalizing x with
  | zero => simp [bruto,peso,iterar]
  | succ d ih =>
    have g := ih (T x)
    have t := separa d x
    have s : 3^peso d (T x)*(x%2) ≤ 3^d := by
      apply le_trans _ (Nat.pow_le_pow_right (show 0<3 by decide) (tope d (T x)))
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e]
    rw [iterar,pow_succ',pow_succ' 3]
    linarith only [g,t,s]

theorem todos_impares (d x : ℕ) (p : 0<x) :
    iterar d (2^d*x-1)=3^d*x-1 ∧ peso d (2^d*x-1)=d := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    have a : 0<2^d*x := by positivity
    have f : T (2^(d+1)*x-1)=2^d*(3*x)-1 := by
      rw [T,pow_succ' 2,mul_assoc,ite_eq_right (by omega),mul_left_comm (2^d)]
      omega
    rw [iterar,peso,f,show (2^(d+1)*x-1)%2=1 by rw [pow_succ',mul_assoc];omega]
    obtain ⟨s,h⟩ := ih (3*x) (by omega)
    rw [s,h,pow_succ,mul_assoc]
    exact ⟨rfl,by omega⟩

theorem positivo_existe (d : ℕ) : ∃ y, 3≤y ∧ minimo (d+1) y<2*minimo d y := by
  let y := 3^(d+1)*2-1
  have hy : 3≤y := by
    have h := Nat.pow_le_pow_right (show 0<3 by decide) (show 1≤d+1 by omega)
    unfold y
    omega
  refine ⟨y,hy,?_⟩
  obtain ⟨x,h,e⟩ := logrado d y
  have u := techo d x
  rw [h,←e] at u
  obtain ⟨a,b⟩ := todos_impares (d+1) 2 (by decide)
  have t := menor (d+1) (2^(d+1)*2-1)
  rw [a,bruto,b] at t
  have g : 3^(d+1)*(2^(d+1)*2-1)+3^(d+1)=2^(d+1)*(y+1) := by
    have r : 0<2^(d+1)*2 := by positivity
    have f : 0<3^(d+1)*2 := by positivity
    unfold y
    rw [←mul_add_one,Nat.sub_add_cancel (show 1≤2^(d+1)*2 by omega),Nat.sub_add_cancel (show 1≤3^(d+1)*2 by omega)]
    ring
  change minimo (d+1) y ≤ _ at t
  have b1 : 3^(d+1)*(2^(d+1)*2-1)+3*3^d=2*2^d*(y+1) := by
    rw [←pow_succ',←pow_succ']
    exact g
  have h3 : 0<3^d := by positivity
  linarith only [u,t,b1,h3]

theorem algun_umbral (d : ℕ) : ∃ q, 0<q ∧ ∃ y, Sobre q d y := by
  obtain ⟨y,hy,h⟩ := positivo_existe d
  let q := minimo (d+1) y+1
  have p : 0<q := by unfold q;omega
  refine ⟨q,p,y,hy,(supera p (by omega)).mpr ?_⟩
  have t := Nat.mul_le_mul_left q (show minimo (d+1) y+1 ≤ 2*minimo d y by omega)
  have b : minimo (d+1) y<q := by unfold q;omega
  linarith only [b,t]

theorem max_fin (q d B y : ℕ) (s : Sobre q d y) :
    ∃ t, Sobre q d t ∧ ∀ x<B, Sobre q d (Dest d x) → Factor d (Dest d x)≤Factor d t := by
  induction B with
  | zero => exact ⟨y,s,fun x h => False.elim (by omega)⟩
  | succ B ih =>
    obtain ⟨t,u,f⟩ := ih
    by_cases h : Sobre q d (Dest d B) ∧ Factor d t<Factor d (Dest d B)
    · refine ⟨_,h.1,?_⟩
      intro x hx p
      rcases lt_or_eq_of_le (show x≤B by omega) with g|g
      · exact (f x g p).trans h.2.le
      · rw [g]
    · refine ⟨_,u,?_⟩
      intro x hx p
      rcases lt_or_eq_of_le (show x≤B by omega) with g|g
      · exact f x g p
      · subst x
        exact le_of_not_gt (fun a => h ⟨p,a⟩)

theorem existe (d : ℕ) : ∃ w, Cima d w := by
  obtain ⟨q,hq,y,h⟩ := algun_umbral d
  obtain ⟨t,u,f⟩ := max_fin q d q y h
  refine ⟨Factor d t,⟨t,u.1,rfl⟩,?_⟩
  intro z hz
  rcases le_or_gt (Factor d z) (Umbral q) with e|e
  · exact e.trans u.2.le
  have s : Sobre q d z := ⟨hz,e⟩
  obtain ⟨x,_,g,_,rfl⟩ := testigo hq s
  exact f _ (by omega) s

theorem hay (u : Cima d w) : ∃ q, 0<q ∧ Umbral q<w := by
  obtain ⟨q,f,y,h⟩ := algun_umbral d
  exact ⟨q,f,h.2.trans_le (u.2 y h.1)⟩

theorem supera_uno (p : 0<q) : 1<Umbral q := by
  unfold Umbral
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem sobre_cota (u : Cima d w) : 1<w := by
  obtain ⟨q,f,h⟩ := hay u
  exact (supera_uno f).trans h

theorem baja (u : Cima d w) (p : Cima (d+1) r) : r≤w := by
  obtain ⟨y,hy,h⟩ := p.1
  obtain ⟨t,e,f⟩ := anterior (d+1) y
  subst y
  have g := paso d t
  have s := previo hy
  refine le_trans (b:=Factor d t) ?_ (u.2 t s)
  rw [←h]
  have v := positivo (d+1) (show 0<t by omega)
  have j := positivo (d+2) (show 0<T t by omega)
  unfold Factor
  rw [div_le_div_iff₀ (by positivity) (by positivity),f,Nat.cast_mul]
  have k : (minimo (d+1) (T t) : ℚ) ≤ (3^(t%2) : ℕ)*(minimo d t : ℚ) := by
    exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℚ) (minimo (d+1) t))]

theorem continua (p : Transporte q d) (h : Umbral q<w) (u : Cima d w) :
    Cima (d+1) w := by
  obtain ⟨r,g⟩ := existe (d+1)
  obtain ⟨y,hy,e⟩ := u.1
  have f := p.1 y ⟨hy,by rwa [e]⟩
  exact ⟨⟨_,f.1.1,f.2.symm.trans e⟩,fun z hz => (g.2 z hz).trans (baja u g)⟩

theorem vacio (p : 0<q) :
    Bueno d q ↔ ∀ y, ¬Sobre q d y := by
  constructor
  · exact fun h y s => ((supera p (by have := s.1;omega)).mp s.2).not_ge (h y s.1)
  · intro h y hy
    exact le_of_not_gt (fun g => h y ⟨hy,(supera p (by omega)).mpr g⟩)

theorem constante_iff :
    (∃ D w, ∀ d≥D, Cima d w) ↔ ¬Collatz := by
  constructor
  · rintro ⟨D,w,h⟩ c
    obtain ⟨q,p,u⟩ := hay (h D le_rfl)
    obtain ⟨d,g⟩ := LeyInversa.ley.mp c q p
    obtain ⟨y,hy,e⟩ := (h (D+d) (by omega)).1
    exact (vacio p).mp (despues g (by omega : d≤D+d)) y ⟨hy,by rwa [e]⟩
  · intro h
    have n := mt LeyInversa.ley.mpr h
    unfold VentajaInversa.Cierre at n
    push Not at n
    obtain ⟨q,p,u⟩ := n
    obtain ⟨D,t⟩ := transporte p
    obtain ⟨w,s⟩ := existe D
    have a := mt (vacio p).mpr (u D)
    push Not at a
    obtain ⟨y,b⟩ := a
    have f := b.2.trans_le (s.2 y b.1)
    refine ⟨D,w,?_⟩
    intro d hd
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction k with
    | zero => exact s
    | succ k ih =>
      rw [←add_assoc]
      exact continua (t _ (by omega)) f ih

theorem cambio_sin_fin :
    Collatz ↔ ∀ N, ∃ d≥N, ∃ w r, Cima d w ∧ Cima (d+1) r ∧ r<w := by
  constructor
  · intro c N
    by_contra! h
    apply constante_iff.mp _ c
    obtain ⟨w,s⟩ := existe N
    refine ⟨N,w,?_⟩
    intro d hd
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction k with
    | zero => exact s
    | succ k ih =>
      rw [←add_assoc]
      obtain ⟨r,g⟩ := existe (N+k+1)
      rwa [le_antisymm (baja ih g) (h _ (by omega) _ _ ih g)] at g
  · intro t
    by_contra h
    obtain ⟨D,w,f⟩ := constante_iff.mpr h
    obtain ⟨d,hD,u,v,a,b,s⟩ := t D
    have unicidad {i : ℕ} {r p : ℚ} (v : Cima i r) (u : Cima i p) : r=p := by
      obtain ⟨x,hx,e⟩ := v.1
      obtain ⟨y,hy,h⟩ := u.1
      exact le_antisymm (e ▸ u.2 _ hx) (h ▸ v.2 _ hy)
    rw [unicidad a (f _ hD),unicidad b (f _ (by omega))] at s
    exact (lt_irrefl _) s

end CodexBMaximo
#print axioms CodexBMaximo.positivo_existe
#print axioms CodexBMaximo.existe
#print axioms CodexBMaximo.sobre_cota
#print axioms CodexBMaximo.baja
#print axioms CodexBMaximo.constante_iff
#print axioms CodexBMaximo.cambio_sin_fin
