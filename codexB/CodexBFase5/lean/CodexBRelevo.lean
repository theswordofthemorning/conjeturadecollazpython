import CodexBFijo

/- Codex B · Fase 5. Un representante que conserva su precio en cada
   prefijo. Las reuniones abreviadas admiten dos relojes independientes. -/
namespace CodexBRelevo
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo
open IgualdadIdentitaria
variable {x y z a b d i j h k : ℕ}

/-- El origen empata el mejor precio inverso a todos sus propios plazos. -/
def Optimo (z : ℕ) : Prop := ∀ d, bruto d z=minimo d (iterar d z)
def Fase (x z : ℕ) : Prop := ∃ i, iterar i x=iterar i z
def Representa (x z : ℕ) : Prop := Fase x z ∧ Optimo z
def Une (x z : ℕ) : Prop := ∃ i j, iterar i x=iterar j z

theorem prefijo (p : bruto (i+j) z=minimo (i+j) (iterar (i+j) z)) :
    bruto i z=minimo i (iterar i z) := by
  rw [ultimo,Salidas.sumar] at p
  exact le_antisymm (Nat.le_of_mul_le_mul_left (p.le.trans (prolongar i j _))
    (by positivity)) (menor _ _)

theorem fijo_optimo (g : ∀ d≥a, CodexBFijo.Gana x d z) : Representa x z := by
  refine ⟨⟨a,(g _ le_rfl).1.symm⟩,?_⟩
  intro i
  have u := g (i+a) (by omega)
  exact prefijo (j:=a) (by rw [u.1];exact u.2)

theorem tardio (r : Representa x z) : ∃ a, ∀ d≥a, CodexBFijo.Gana x d z := by
  obtain ⟨⟨i,e⟩,g⟩ := r
  refine ⟨i,?_⟩
  intro d h
  have p := siempre e h
  exact ⟨p.symm,by rw [p];exact g d⟩

theorem equivalencia (hx : 0<x) :
    ∃ D, ∀ d≥D, ∀ z, CodexBFijo.Gana x d z ↔ Representa x z := by
  obtain ⟨D,u⟩ := estabiliza hx
  refine ⟨D,?_⟩
  intro d hd z
  rw [(u d hd).1 z]
  constructor
  · intro g
    exact fijo_optimo (a:=D) (fun i hi => ((u i hi).1 z).mpr g)
  · intro h
    obtain ⟨a,r⟩ := tardio h
    exact ((u (D+a) (by omega)).1 z).mp (r _ (by omega))

theorem representante (hx : 0<x) : ∃ z, 0<z ∧ Representa x z := by
  obtain ⟨z,D,g⟩ := fijo hx
  exact ⟨z,previo_pos hx (g D le_rfl), fijo_optimo g⟩

theorem dos (x : ℕ) (hx : 0<x) :
    3*iterar 2 x ≤ bruto 2 x ∧ (2<x → 3*iterar 2 x < bruto 2 x) := by
  rw [bruto,peso,peso,peso,iterar,iterar,iterar]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (T x) with f|f <;>
    rw [h,f] <;> unfold T at * <;> split_ifs at * <;> omega

theorem pares (k : ℕ) (hx : 0<x) :
    3^k*iterar (2*k) x ≤ bruto (2*k) x ∧
    (2<x → 0<k → 3^k*iterar (2*k) x < bruto (2*k) x) := by
  induction k generalizing x with
  | zero => simp [iterar,bruto,peso]
  | succ k ih =>
    have u := (ih (BasesPadres.positivo 2 x hx)).1
    have f := dos x hx
    rw [Nat.mul_succ,add_comm (2*k) 2,ultimo,Salidas.sumar,pow_succ']
    have a : 3 * (3 ^ k * iterar (2*k) (iterar 2 x)) ≤
        3^peso (2*k) (iterar 2 x) * (3*iterar 2 x) := by
      unfold bruto at u
      linarith only [u]
    rw [mul_assoc]
    exact ⟨a.trans (Nat.mul_le_mul_left _ f.1),
           fun t _ => a.trans_lt (Nat.mul_lt_mul_of_pos_left (f.2 t) (by positivity))⟩

theorem raiz (p : x=1 ∨ x=2) (k : ℕ) :
    iterar (2*k) x=x ∧ bruto (2*k) x=3^k*x := by
  induction k with
  | zero => simp [iterar,bruto,peso]
  | succ k ih =>
    have v : iterar 2 x=x ∧ peso 2 x=1 := by rcases p with rfl|rfl <;> decide
    rw [Nat.mul_succ,Salidas.sumar,ultimo,ih.1,ih.2,v.1,v.2,pow_one,pow_succ',mul_assoc]
    exact ⟨rfl,rfl⟩

theorem solo_raiz (hx : 0<x) (g : Optimo x) (t : Mayoria.Llega x) : x=1 ∨ x=2 := by
  obtain ⟨a,ha⟩ := t
  by_contra h
  let k := a+1
  have f : iterar (2*k) x=1 ∨ iterar (2*k) x=2 := by
    have b : 2*k=a+(a+2) := by unfold k;omega
    rw [b,Salidas.sumar,ha]
    exact Mayoria.alterna _
  have r := raiz f k
  have z := menor (2*k) (iterar (2*k) x)
  rw [r.1,r.2,←g] at z
  exact ((pares k hx).2 (by omega) (by unfold k;omega)).not_ge z

theorem optima_raiz (p : x=1 ∨ x=2) : Optimo x := by
  intro d
  apply prefijo (j:=d)
  rw [←two_mul]
  have h := raiz p d
  obtain ⟨z,g⟩ := existe x (2*d)
  have a := (pares d (previo_pos (by omega) g)).1
  rw [g.1,h.1,g.2] at a
  exact le_antisymm (by rwa [h.2]) (menor _ _)

/-- Una entrada par óptima obliga a que lo sea también su mitad. -/
theorem partir (g : Optimo (2*x)) : Optimo x := by
  intro d
  have h := g (d+1)
  have e : iterar (d+1) (2*x)=iterar d x := by simp [iterar,T]
  rw [par,e] at h
  exact le_antisymm (Nat.le_of_mul_le_mul_left (h.le.trans (doble d _))
    (by decide)) (menor _ _)

theorem quitar (hx : 0<x) (g : Optimo x) :
    ∃ h z, x=2^h*z ∧ iterar h x=z ∧ z%2=1 ∧ Optimo z := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : x%2=0
    · have u : 2*(x/2)=x := by omega
      have v : Optimo (x/2) := partir (by rwa [u])
      obtain ⟨h,z,p,r,i,o⟩ := ih (x/2) (by omega) (by omega) v
      exact ⟨h+1,z,by rw [pow_succ',mul_assoc,←p,u],
        by rw [iterar,T,ite_eq_left a,r], i,o⟩
    · exact ⟨0,x,by simp,rfl,by omega,g⟩

theorem impar_cercano (hx : 0<x) :
    ∃ h z, z%2=1 ∧ Representa (iterar h x) z := by
  obtain ⟨v,p,⟨⟨d,a⟩,g⟩⟩ := representante hx
  obtain ⟨h,z,_,u,i,o⟩ := quitar p g
  refine ⟨h,z,i,⟨d,?_⟩,o⟩
  rw [←u,←Salidas.sumar,←Salidas.sumar,add_comm h d,Salidas.sumar,Salidas.sumar,a]

theorem criterio_impar :
    Collatz ↔ ∀ z, z%2=1 → Optimo z → z=1 := by
  constructor
  · intro c z i g
    have hz : 0<z := by omega
    have a := solo_raiz hz g (LeyInversa.alcanza (LeyInversa.ley.mp c) z hz)
    omega
  · intro t x hx
    obtain ⟨h,z,i,⟨⟨d,e⟩,g⟩⟩ := impar_cercano hx
    rw [t z i g,←Salidas.sumar] at e
    exact (llega_a_1_iff x).mpr (QuinceMenos.encuentro (i:=h+d) (j:=d) e)

end CodexBRelevo
#print axioms CodexBRelevo.equivalencia
#print axioms CodexBRelevo.representante
#print axioms CodexBRelevo.optima_raiz
#print axioms CodexBRelevo.solo_raiz
#print axioms CodexBRelevo.impar_cercano
#print axioms CodexBRelevo.criterio_impar
