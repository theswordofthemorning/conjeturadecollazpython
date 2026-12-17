/- Los dos presupuestos con exponentes enteros y redondeo
   conservador. La cota del bosque admite incluso dos factores W+1. -/
import PesoDescartes
namespace PresupuestoDoble
open PesoDescartes PesoUmbral BinomialesCaida TramosDisjuntos CapasPrefijos
variable {h H W M L E A N : Nat}

def nivel (h : Nat) := 89887*h/100000
def ancho (h : Nat) := (28*(h+1)+24)/25+3
def plazo (h : Nat) := 2101*h/10000-1

theorem altura (g : 4194304≤h) : ∃ H, h+1≤2^H ∧ 4194304*H≤23*h := by
  refine ⟨h.log2+1,Nat.lt_log2_self,?_⟩
  have a : 22≤h.log2 := (Nat.le_log2 (by omega)).mpr g
  have b := Nat.log2_self_le (show h≠0 by omega)
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le a
  rw [e] at b ⊢
  have u (k : Nat) : 4194304*(22+k+1)≤23*2^(22+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 22,Nat.pow_succ]
      omega
  exact Nat.le_trans (u j) (Nat.mul_le_mul_left _ b)

theorem margenes (g : 4194304≤h) (u : 4194304*H≤23*h) :
    H+cota (nivel h)+1≤exponente h ∧ 2*nivel h+2≤28*h/25+exponente h ∧
    2*(H+1)+cota (ancho h)+1≤exponente h+plazo h ∧
    2*H+5≤plazo h ∧ ancho h≤2*h := by
  unfold cota nivel exponente ancho plazo
  omega

theorem menores (a : L+1≤2^H) (b : H+cota L+1≤E) (r : 2*L+2≤N+E) (t : 2^N≤M) :
    M*DemoraDiadica.acumulada L+2*2^L*2^L<M*(2^E+1) := by
  have p : 2*DemoraDiadica.acumulada L≤2^E := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (lentas L))
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)) ?_
    rw [← Nat.pow_add,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) b
  have q : 2*(2*2^L*2^L)≤M*2^E := by
    calc
      _ = 2^(2*L+2) := by
        rw [Nat.two_mul L,Nat.pow_add,Nat.pow_add,show (2:Nat)^2=2*2 by decide]; ac_rfl
      _ ≤ 2^(N+E) := Nat.pow_le_pow_right (by decide) r
      _ ≤ _ := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ t
  have z := Nat.mul_le_mul_left M p
  rw [Nat.mul_left_comm M] at z
  have := Nat.pow_pos (n:=N) (by decide : 0<2)
  rw [Nat.mul_succ]
  omega

theorem tardias (a : W+1≤2^(H+1)) (b : 2*(H+1)+cota W+1≤E+A)
    (r : 2*H+5≤A) :
    bosque (piso W) W 0+(2^E+1)*borde W<(2^E+1)*2^A := by
  have p : 2*bosque (piso W) W 0≤2^E*2^A := by
    have u := Nat.le_trans (presupuesto W) (Nat.mul_le_mul (by omega : W≤2^(H+1))
      (Nat.mul_le_mul_right _ a))
    refine Nat.le_trans (Nat.mul_le_mul_left _ u) ?_
    rw [← Nat.mul_assoc (2^(H+1)),← Nat.pow_add,← Nat.pow_add,← Nat.pow_succ',← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q : 2*borde W≤2^A := by
    have y := Nat.mul_le_mul a a
    have v : 2*borde W≤8*(2^(H+1)*2^(H+1)) := by
      unfold borde
      grind
    refine Nat.le_trans v ?_
    rw [show 8=2^3 by decide,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have m := Nat.mul_le_mul_left (2^E+1) q
  rw [Nat.mul_left_comm _ 2] at m
  have z := Nat.pow_pos (n:=A) (by decide : 0<2)
  rw [Nat.succ_mul (2^E) (2^A)] at m ⊢
  omega

end PresupuestoDoble
#print axioms PresupuestoDoble.altura
#print axioms PresupuestoDoble.margenes
#print axioms PresupuestoDoble.menores
#print axioms PresupuestoDoble.tardias
