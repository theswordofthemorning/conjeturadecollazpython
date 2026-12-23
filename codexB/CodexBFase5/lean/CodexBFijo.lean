import LeyInversa

/- Codex B · Fase 5. Orígenes óptimos a lo largo de un mismo viajero. -/
namespace CodexBFijo
open Salidas Reinicios Cota PrimeraAfin CitasProporcionales PrecioCamino PrecioInverso
variable {x z y d i j k a b l r q : ℕ}

/-- Se conserva el viajero x. El visitante z tiene exactamente el mismo reloj. -/
def Gana (x d z : ℕ) : Prop :=
  iterar d z = iterar d x ∧ bruto d z = minimo d (iterar d x)

theorem existe (x d : ℕ) : ∃ z, Gana x d z := by
  obtain ⟨z,h,e⟩ := logrado d (iterar d x)
  exact ⟨z,h,e.symm⟩

theorem previo_pos (hx : 0<x) (g : Gana x d z) : 0<z := by
  have e := g.1
  have p := BasesPadres.positivo d x hx
  by_contra! h
  rw [show z=0 by omega, Precision.cero] at e
  omega

theorem cota_inicial (z i : ℕ) : z ≤ 2^i*iterar i z :=
  (Nat.le_mul_of_pos_left z (show 0 < 3^peso i z by positivity)).trans (BasesPadres.cota i z)

theorem baja (r : ℕ) (h : ∃ i, i ≤ d ∧ iterar i z < r) :
    ∃ i, i ≤ d ∧ iterar i z < r ∧ Inicial i z ∧ ∀ j<i, r ≤ iterar j z := by
  have a := Nat.find_spec h
  refine ⟨Nat.find h,a.1,a.2,?_,?_⟩
  · intro j hj e
    exact Nat.find_min h hj ⟨by omega, e ▸ a.2⟩
  · intro j hj
    by_contra! u
    exact Nat.find_min h hj ⟨by omega,u⟩

/-- Separación uniforme del recorrido propio respecto del producto trivial.
    Tras x pasos forzosamente se ha usado un impar. -/
theorem margen (hx : 0<x) :
    ∃ q, 0 < q ∧ ∀ d≥x, q*bruto d x + 2^d*iterar d x < q*(2^d*iterar d x) := by
  let m := 2^x*iterar x x
  have hm : 0<m := Nat.lt_of_lt_of_le hx (cota_inicial x x)
  have p : 0 < peso x x := by
    by_contra! w
    have e := todo_par (show peso x x = 0 by omega)
    have g := Nat.le_mul_of_pos_right (2^x) (BasesPadres.positivo x x hx)
    have t := Nat.lt_two_pow_self (n:=x)
    omega
  have f : bruto x x < m := estricto p
  refine ⟨m+1,by omega,?_⟩
  intro d hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have u : (m+1)*bruto x x < m*m := by
    have a := Nat.mul_le_mul_left (m+1) (show bruto x x+1 ≤ m by omega)
    linarith only [a]
  have b : 3^peso k (iterar x x)*m ≤ 2^(x+k)*iterar (x+k) x := by
    rw [Salidas.sumar,pow_add]
    unfold m
    rw [mul_left_comm, mul_assoc]
    exact Nat.mul_le_mul_left _ (BasesPadres.cota _ _)
  rw [ultimo]
  have z := Nat.mul_lt_mul_of_pos_left u (show 0<3^peso k (iterar x x) by positivity)
  linarith only [z,Nat.mul_le_mul_left m b]

/-- En una trayectoria inyectiva todo ganador toca un sitio bajo.
    El desfase único F4-105 acota la fecha en que lo hace. -/
theorem acotados_fuga (hx : 0<x) (inj : Function.Injective (fun i => iterar i x)) :
    ∃ N B, ∀ d≥N, ∀ z, Gana x d z → z < B := by
  obtain ⟨q,_,u⟩ := margen hx
  let R := 32^(9280*q)
  obtain ⟨k,h⟩ := LeyInversa.tarde inj R
  refine ⟨x,2^k*R,?_⟩
  intro d hd z g
  have e := g.1
  have p : Inicial d z := by
    intro i hi a
    have t : iterar (d+(d-i)) x=iterar d x := by
      rw [Salidas.sumar,←e,←a,←Salidas.sumar, show i+(d-i)=d by omega,a]
    have v : d+(d-i)=d := inj t
    omega
  have lo : ∃ i, i < d ∧ iterar i z < R := by
    by_contra! al
    have v := alta p (previo_pos hx g) q al
    rw [e,g.2,mul_assoc] at v
    have b := Nat.mul_le_mul_left q (menor d x)
    exact (u d hd).not_ge (v.trans (Nat.add_le_add_right b _))
  obtain ⟨i,hi,hr⟩ := lo
  have a := h _ hr (d-i) d (by
    rw [←Salidas.sumar,show i+(d-i)=d by omega, e])
  exact (cota_inicial z i).trans_lt
    (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hr (by positivity))


/-- Una vuelta estricta, repetida un número finito de veces, duplica
    el producto. También vale en el ciclo que contiene al 1. -/
theorem duplica {v w : ℕ} (p : 0<v) (h : v<w) : ∃ n : ℕ, 2*v^n < w^n := by
  have aux (n : ℕ) : (v+n)*v^n ≤ v*w^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have u := Nat.mul_le_mul_right (v+1) ih
      have a := Nat.mul_le_mul_left (v*w^n) (show v+1 ≤ w from h)
      rw [pow_succ,pow_succ]
      linarith only [u,a, Nat.zero_le (n*v^n)]
  refine ⟨v+1, Nat.lt_of_mul_lt_mul_left (a:=v) ?_⟩
  have r : 0<v^(v+1) := by positivity
  linarith only [aux (v+1),r]

theorem vuelta_doble (hy : 0<y) (hl : 0<l) (e : iterar l y=y) :
    ∃ L, iterar L y=y ∧ 2*3^peso L y < 2^L := by
  have u : 0 < peso l y := by
    by_contra! p
    have a := todo_par (show peso l y=0 by omega)
    rw [e] at a
    have b := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (by omega : l≠0)) hy
    omega
  have v := estricto u
  rw [e] at v
  obtain ⟨n,c⟩ := duplica (by positivity) (Nat.lt_of_mul_lt_mul_right v)
  have rep (k : ℕ) : iterar (l*k) y = y ∧ peso (l*k) y=peso l y*k := by
    induction k with
    | zero => simp [iterar,peso]
    | succ k ih =>
      rw [Nat.mul_succ,Salidas.sumar,sumaPeso,ih.1,e,ih.2,Nat.mul_succ]
      exact ⟨rfl,rfl⟩
  refine ⟨l*n,(rep n).1,?_⟩
  rw [(rep n).2,pow_mul,pow_mul]
  exact c

theorem giro (e : iterar l y=y) (k : ℕ) :
    iterar l (iterar k y)=iterar k y ∧ peso l (iterar k y)=peso l y := by
  have f := sumaPeso k l y
  rw [add_comm k l,sumaPeso,e] at f
  refine ⟨?_,by omega⟩
  rw [←Salidas.sumar,add_comm,Salidas.sumar,e]

/-- En una llegada óptima a y periódico, antes de L ya se debe haber
    tocado un sitio pequeño. Si no, se cambia el prefijo por pares y se
    emplean L pasos en el ciclo, ganando estrictamente. -/
theorem entra_pronto (hz : 0<z) (e : iterar d z=y) (p : bruto d z=minimo d y)
    (v : iterar l y=y) (u : 2*3^peso l y < 2^l)
    (hi : i≤d) (ini : Inicial i z) (al : ∀ j<i, 32^(9280*2) ≤ iterar j z) :
    i<l := by
  by_contra! ge
  have a := alta ini hz 2 al
  rw [mul_assoc] at a
  have b : 2^i*iterar i z ≤ 2*bruto i z := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  let k := i-l
  have ik : k+l=i := by unfold k;omega
  have f : iterar j (iterar i z)=y := by rw [←Salidas.sumar];exact e
  have r := VentajaInversa.crece j k y
  have m := menor j (iterar i z)
  rw [f] at m
  have s := prolongar (j+k) l y
  rw [v,add_assoc,ik,add_comm j i,←p,ultimo] at s
  have h : bruto i z ≤ 3^peso l y*(2^k*iterar i z) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^peso j (iterar i z) by positivity)
    have a1 := Nat.mul_le_mul_left (2^k) m
    unfold bruto at a1
    exact s.trans ((Nat.mul_le_mul_left _ (r.trans a1)).trans (le_of_eq (by ring)))
  have strict := Nat.mul_lt_mul_of_pos_right u (show 0<2^k*iterar i z by
    have := BasesPadres.positivo i z hz
    positivity)
  have d2 : 2^l*2^k=2^i := by rw [←pow_add,add_comm,ik]
  rw [←mul_assoc (2^l),d2] at strict
  linarith only [h,strict,b]

theorem cota_orbita (x : ℕ) (e : iterar l (iterar a x)=iterar a x) (hl : 0<l) :
    ∃ R, ∀ d, iterar d x < R := by
  let R := 1 + ∑ i ∈ Finset.range (a+l), iterar i x
  refine ⟨R,?_⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases u : d<a+l
    · have g : iterar d x ≤ ∑ i ∈ Finset.range (a+l), iterar i x :=
        Finset.single_le_sum (f:=fun i => iterar i x) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.mpr u)
      unfold R
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a+l≤d by omega)
    rw [Salidas.sumar,Salidas.sumar,e,←Salidas.sumar]
    exact ih _ (by omega)

theorem acotados_ciclo (hx : 0<x) (hl : 0<l) (e : iterar l (iterar a x)=iterar a x) :
    ∃ N B, ∀ d≥N, ∀ z, Gana x d z → z < B := by
  obtain ⟨R,t⟩ := cota_orbita x e hl
  obtain ⟨L,v,u⟩ := vuelta_doble (BasesPadres.positivo a x hx) hl e
  let A := 32^(9280*2)+R
  refine ⟨a,2^L*A,?_⟩
  intro d hd z g
  have pd : iterar L (iterar d x)=iterar d x ∧ peso L (iterar d x)=peso L (iterar a x) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Salidas.sumar]
    exact giro v k
  have pos := previo_pos hx g
  have low : iterar d z < A := by rw [g.1];exact lt_of_lt_of_le (t d) (Nat.le_add_left _ _)
  obtain ⟨i,hi,hr,ini,al⟩ := baja A (z:=z) (d:=d) ⟨d,le_rfl,low⟩
  have c := entra_pronto pos g.1 g.2 pd.1 (by rw [pd.2];exact u) hi ini
    (fun j hj => (Nat.le_add_right _ R).trans (al j hj))
  exact (cota_inicial z i).trans_lt
    (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) c.le) hr (by positivity))


theorem acotados (hx : 0<x) : ∃ N B, ∀ d≥N, ∀ z, Gana x d z → z < B := by
  by_cases h : Function.Injective (fun i => iterar i x)
  · exact acotados_fuga hx h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,f,n⟩ := h
  rcases lt_or_gt_of_ne n with g | g
  · apply acotados_ciclo (a:=i) (l:=j-i) hx (by omega)
    rw [←Salidas.sumar,show i+(j-i)=j by omega,f]
  · apply acotados_ciclo (a:=j) (l:=i-j) hx (by omega)
    rw [←Salidas.sumar,show j+(i-j)=i by omega,f]

theorem siempre {a b : ℕ} (e : iterar a z=iterar a x) (u : a≤b) :
    iterar b z=iterar b x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Salidas.sumar,Salidas.sumar,e]

theorem comunes (x B : ℕ) :
    ∃ D, ∀ d≥D, ∀ z<B, ∀ i, iterar i z=iterar i x → iterar d z=iterar d x := by
  induction B with
  | zero => exact ⟨0,fun _ _ z hz => False.elim (by omega)⟩
  | succ B ih =>
    obtain ⟨D,h⟩ := ih
    by_cases u : ∃ i, iterar i B=iterar i x
    · obtain ⟨i,hi⟩ := u
      refine ⟨D+i,?_⟩
      intro d hd z hz j e
      rcases lt_or_eq_of_le (show z≤B by omega) with c|c
      · exact h d (by omega) z c j e
      · rw [c];exact siempre hi (by omega)
    · refine ⟨D,?_⟩
      intro d hd z hz i e
      have g : z≠B := by rintro rfl;exact u ⟨i,e⟩
      exact h d hd z (by omega) i e

/-- La misma lista completa de ganadores, incluso con empates.
    Se obtiene también una fórmula exacta para el precio posterior. -/
theorem estabiliza (hx : 0<x) :
    ∃ D, ∀ d≥D, (∀ z, Gana x d z ↔ Gana x D z) ∧
      minimo d (iterar d x) = 3^peso (d-D) (iterar D x) * minimo D (iterar D x) := by
  obtain ⟨N,B,h⟩ := acotados hx
  obtain ⟨E,k⟩ := comunes x B
  let D := N+E
  refine ⟨D,?_⟩
  intro d hd
  have v (z : ℕ) (e : iterar D z=iterar D x) :
      bruto d z=3^peso (d-D) (iterar D x)*bruto D z := by
    have a := ultimo D (d-D) z
    rwa [show D+(d-D)=d by omega,e] at a
  have a (z : ℕ) (g : Gana x d z) : iterar D z=iterar D x :=
    k D (Nat.le_add_left _ _) z (h d ((Nat.le_add_right N E).trans hd) z g) d g.1
  have f : minimo d (iterar d x)=3^peso (d-D) (iterar D x)*minimo D (iterar D x) := by
    apply le_antisymm
    · have s := prolongar D (d-D) (iterar D x)
      rwa [←Salidas.sumar,show D+(d-D)=d by omega] at s
    · obtain ⟨z,g⟩ := existe x d
      rw [←g.2,v z (a z g)]
      exact Nat.mul_le_mul_left _ (by rw [←a z g];exact menor _ _)
  refine ⟨?_,f⟩
  intro z
  constructor
  · intro g
    refine ⟨a z g,?_⟩
    have p := g.2
    rw [v z (a z g),f] at p
    exact Nat.eq_of_mul_eq_mul_left (by positivity) p
  · intro g
    refine ⟨siempre g.1 hd,?_⟩
    rw [v z g.1,g.2,f]

theorem fijo (hx : 0<x) : ∃ z D, ∀ d≥D, Gana x d z := by
  obtain ⟨D,f⟩ := estabiliza hx
  obtain ⟨z,g⟩ := existe x D
  exact ⟨z,D,fun d hd => ((f d hd).1 z).mpr g⟩

theorem paso_fijo (hx : 0<x) :
    ∃ D, ∀ d≥D, minimo (d+1) (iterar (d+1) x)=3^(iterar d x%2)*minimo d (iterar d x) := by
  obtain ⟨z,D,g⟩ := fijo hx
  refine ⟨D,?_⟩
  intro d hd
  rw [←(g (d+1) (by omega)).2,final,(g d hd).1,(g d hd).2]

end CodexBFijo

#print axioms CodexBFijo.acotados_fuga
#print axioms CodexBFijo.acotados_ciclo
#print axioms CodexBFijo.estabiliza
#print axioms CodexBFijo.fijo
#print axioms CodexBFijo.paso_fijo
