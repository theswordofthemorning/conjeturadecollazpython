import CodexBPrimeraTrasLaRacha

/- Codex B · Primera fecha desde el corte en que la pendiente
   es menor que dos. La entrada conserva la pendiente alta y
   la mitad queda por debajo del viajero original. -/
namespace CodexBPrimeraBanda
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBProlongaLaAltura (altas coste supera)
open CodexBPrimeraTrasLaRacha (mitad altura)
open CodexBRelojSinCota (vista sufijo)
open CodexBVisita (Primera paso)
open CodexBImpulsoDelUltimo (racha)
open CodexBCincoDescartes (Descarta descarta)
attribute [local irreducible] T iterar peso
variable {j d y x a i : ℕ}
set_option maxHeartbeats 1800000

def entrada (j d y : ℕ) := j≤d ∧ 3^peso d y<2^(d+1) ∧
    ∀ i, j ≤ i → i<d → 2^(i+1)≤3^peso i y
def cierre (a x : ℕ) := 4≤a ∧ 2^a∣x+1 ∧ 4∣iterar a x
def signo (j d a y : ℕ) := entrada j d y ∧ cierre a (iterar d y)
def M (d y : ℕ) := iterar d y/2

theorem piso (h : altas j y) (e : entrada j d y) : altas d y := by
  intro i u l
  rcases le_or_gt i j with b|b
  · exact h i u b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  have f := e.2.2 k (by omega) (by omega)
  have g : peso k y ≤ peso (k+1) y := by rw [Cota.sumaPeso];omega
  apply lt_of_le_of_ne (f.trans (Nat.pow_le_pow_right (by decide) g))
  intro t
  have a : 2∣3^peso (k+1) y := by rw [←t];exact dvd_pow_self _ (by omega)
  exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow a)

theorem fuerza (h : altas d y) (c : cierre a (iterar d y)) : altas (d+a+2) y := by
  obtain ⟨p,v,_⟩ := c
  intro i u l
  rcases le_or_gt i d with e|e
  · exact h i u e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e.le
  rw [Cota.sumaPeso,pow_add,pow_add]
  apply Nat.mul_lt_mul_of_le_of_lt (CodexBProlongaLaAltura.minimo h) _ (by positivity)
  rcases le_or_gt n a with r|r
  · rw [(racha v r).2]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have t : a≤peso n (iterar d y) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r.le
    rw [Cota.sumaPeso,(racha v le_rfl).2];omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (by omega : n≤a+2))
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) t)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [show 4+k+2=6+k by omega,pow_add,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) k)
    (by positivity)

theorem grande (h : altas j y) (e : entrada j d y)
    (v : 2^(d+1)*(d+1)≤y) : iterar d y < 2*y := by
  have g := coste (piso h e)
  have t := e.2.1
  have m : 3^peso d y*(d+1)≤y := (Nat.mul_le_mul_right _ t.le).trans v
  have b := Nat.mul_le_mul_right y (show 3^peso d y+1≤2^(d+1) from t)
  rw [add_mul,one_mul,pow_succ,mul_assoc] at b
  rw [add_assoc y,mul_add _ (iterar d y) 1,mul_one,mul_add _ y (d+1)] at g
  have p : 0<2^d := by positivity
  exact Nat.lt_of_mul_lt_mul_left (by omega : 2^d*iterar d y<2^d*(2*y))

structure Acierto (d a y : ℕ) : Prop where
  orden : 0<M d y ∧ M d y<y
  encuentro : iterar (d+a+2) y = iterar (a+1) (M d y)
  pendiente : altas (d+a+2) y
  encima : ∀ i, 0 < i → i≤d+a+2 → y < iterar i y
  visita : vista y (d+a+2)
  primero : Primera y (d+a+2) ↔ ¬vista y (d+a)
  tacha : Descarta y (M d y)

theorem aplica (h : altas j y) (e : signo j d a y) (o : iterar d y<2*y) : Acierto d a y := by
  obtain ⟨g,c⟩ := e
  have r := fuerza (piso h g) c
  obtain ⟨l,v,p⟩ := c
  have f := supera r (by omega : 0<y)
  have m : 0<M d y ∧ M d y<y := by
    have z : 16∣iterar d y+1 := dvd_trans (pow_dvd_pow 2 l) v
    unfold M;omega
  have w : iterar (d+a+2) y = iterar (a+1) (M d y) := by
    rw [add_assoc d,sumar,mitad (by omega) v p]
    rfl
  have t : vista y (d+a+2) := ⟨_,m.1,m.2,_,w.symm⟩
  refine ⟨m,w,r,f,t,⟨fun z=>z.2 _ (by omega),fun z=>⟨t,?_⟩⟩,
    descarta m.1 m.2 ((CodexBIdentidad.shortcut _ _).mpr ⟨_,_,w⟩)⟩
  intro i k s
  obtain ⟨x,b,q,n,D⟩ := sufijo (show vista y i from s) (by omega : i≤d+a+1)
  cases n with
  | zero =>
    rw [iterar] at D
    have := f (d+a+1) (by omega) (by omega)
    omega
  | succ n =>
    have g1 := (altura (by omega : 0<a) v).1
    rw [paso,paso,sumar d a] at D
    apply z
    refine ⟨x,b,q,n,?_⟩
    rw [sumar]
    rw [T,T] at D
    split_ifs at D <;> omega

end CodexBPrimeraBanda
#print axioms CodexBPrimeraBanda.piso
#print axioms CodexBPrimeraBanda.fuerza
#print axioms CodexBPrimeraBanda.grande
#print axioms CodexBPrimeraBanda.aplica
