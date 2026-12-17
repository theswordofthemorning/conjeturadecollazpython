/- La ausencia de caída durante h pasos en [2^h,2^(h+1))
   queda entre dos recuentos de paridad con barrera. -/
import BarreraInferior
namespace DemoraDiadica
open Salidas PalabrasExcursion BarreraInferior TiempoTecho
variable {x h n k l M : Nat}

def Tarda (h x : Nat) := ∀ i, i≤h → x≤iterar i x
def inferior (h : Nat) := arbol estricta h 0 0
def superior (h : Nat) := arbol holgada h 0 0
def acumulada (h : Nat) := suma superior (h+1)

theorem basta (p : camino estricta h 0 0 x=1) : Tarda h x := by
  intro i t
  have g := criterio.mp p i t
  simp only [estricta,decide_eq_true_eq,Nat.zero_add] at g
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right x g) (CapasPrefijos.multiplicador i x))
    (Nat.pow_pos (by decide))

theorem exige (a : 2^h≤x) (p : Tarda h x) : camino holgada h 0 0 x=1 := by
  apply criterio.mpr
  intro i t
  simp only [holgada,decide_eq_true_eq,Nat.zero_add]
  have u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) t) a
  have y := Nat.le_trans (Nat.mul_le_mul_left (2^i) (p i t)) (Nat.le_refl _)
  have z := Nat.lt_of_le_of_lt y (RetornoExcursion.final i x)
  have v := Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left _ (by omega : x+2^i≤2*x))
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at v
  exact Nat.lt_of_mul_lt_mul_right v

theorem muchos (a b h : Nat) (g : b%2=1) :
    Muchos (inferior h) (fun u => u<2^h ∧ Tarda h (a+b*u)) := by
  unfold inferior
  rw [← total estricta h 0 0 a b g]
  have q := extraer (fun i => camino estricta h 0 0 (a+b*i)) (2^h)
    (fun _ => binario _ _ _ _ _)
  exact imagen (f:=id) q (fun _ t => ⟨t.1,basta t.2⟩) (fun _ _ _ _ e => e)

open Classical in
noncomputable def cuentaLenta (H x : Nat) :=
  if 0<x ∧ Tarda H x then 1 else 0

theorem capa (t : l≤h) :
    suma (fun i => cuentaLenta h (2^l+i)) (2^l)≤superior l := by
  unfold superior
  rw [← total holgada l 0 0 (2^l) 1 (by decide)]
  apply SumaParidades.comparar
  intro i _
  rw [Nat.one_mul]
  unfold cuentaLenta
  split
  next p =>
    have v := exige (h:=l) (x:=2^l+i) (by omega) (fun j e => p.2 j (by omega))
    exact Nat.le_of_eq v.symm
  exact Nat.zero_le _

theorem capas (u : l≤h) :
    suma (cuentaLenta h) (2^(l+1))≤acumulada l := by
  unfold acumulada
  induction l with
  | zero =>
    have b : cuentaLenta h 0=0 := by unfold cuentaLenta; simp
    have v := capa (l:=0) (h:=h) (by omega)
    simpa [suma,b] using v
  | succ l ih =>
    rw [Nat.pow_succ,Nat.mul_two,CapasPrefijos.partir]
    have y := Nat.add_le_add (ih (by omega)) (capa u)
    exact y

theorem tardan (b : M<2^(h+1)) (p : Muchos k (fun x => 0<x ∧ x≤M ∧ Tarda h x)) :
    k≤acumulada h := by
  obtain ⟨f,a,d⟩ := p
  have w := SumaParidades.inyectiva (cuentaLenta h) (g:=f) (l:=k) (n:=2^(h+1))
    (fun i g => Nat.lt_of_le_of_lt (a i g).2.1 b)
    (fun i j t r e => by have := d i j (by omega) r e; omega)
  have v : k*1≤suma (fun i => cuentaLenta h (f i)) k := by
    apply SumaParidades.inferior
    intro i r
    unfold cuentaLenta
    rw [if_pos ⟨(a i r).1,(a i r).2.2⟩]
    exact Nat.le_refl _
  rw [Nat.mul_one] at v
  exact Nat.le_trans v (Nat.le_trans w (capas (Nat.le_refl h)))

end DemoraDiadica
#print axioms DemoraDiadica.basta
#print axioms DemoraDiadica.exige
#print axioms DemoraDiadica.muchos
#print axioms DemoraDiadica.tardan
