import CuatroImpares

/-! Intervalo de la imagen a un plazo variable. Se divide por el precio
del prefijo y se multiplica por 3^H para conservar enteros. Los sumandos
sólo aparecen al salir de un impar y cada valor del peso se cobra una vez. -/
namespace Deriva
open Salidas Reinicios FechaImpar CuatroImpares
set_option maxHeartbeats 18000000

variable {H i v x j y w : Nat} {f : Nat → Nat}

def valida (H : Nat) (f : Nat → Nat) : Bool :=
  (List.range H).all fun i => (List.range (i+1)).all fun v =>
    decide (100*2^i≤101*3^v → 2^i*3^(H-(v+1))+f (v+1)≤f v)

def sitio (H i v x : Nat) := 2^i*3^(H-v)*x

structure Tramo (i v x j y w : Nat) : Prop where
  bajo : v≤i
  llega : iterar j x=y
  impares : v+peso j x=w
  piso : ∀ l, l≤j → 100*2^(i+l)≤101*3^(v+peso l x)

theorem inicio (a : Tramo i v x j y w) : 100*2^i≤101*3^v := by
  simpa [peso] using a.piso 0 (Nat.zero_le _)

theorem siguiente (a : Tramo i v x (j+1) y w) :
    Tramo (i+1) (v+x%2) (T x) j y w := by
  obtain ⟨b,e,p,li⟩ := a
  rw [peso] at p
  refine ⟨by omega,e,by omega,?_⟩
  intro l ll
  have d := li (l+1) (by omega)
  rw [peso,← Nat.add_assoc v,show i+(l+1)=i+1+l by omega] at d
  exact d

theorem incremento (ok : valida H f=true) (lim : i<H) (bv : v≤i)
    (alto : 100*2^i≤101*3^v) :
    sitio H i v x ≤ sitio H (i+1) (v+x%2) (T x) ∧
    sitio H (i+1) (v+x%2) (T x)+f (v+x%2) ≤ sitio H i v x+f v := by
  have c := List.all_eq_true.mp ok i (List.mem_range.mpr lim)
  have d := of_decide_eq_true (List.all_eq_true.mp c v (List.mem_range.mpr (by omega))) alto
  unfold sitio
  rcases Nat.mod_two_eq_zero_or_one x with a|a
  · have t : 2*T x=x := by unfold T; rw [if_pos a]; omega
    rw [a,Nat.add_zero,Nat.pow_succ,Nat.mul_right_comm (2^i) 2,Nat.mul_assoc _ 2,t]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  have t : 2*T x=3*x+1 := by unfold T; rw [if_neg (by omega)]; omega
  rw [a,Nat.pow_succ,Nat.mul_right_comm (2^i) 2,Nat.mul_assoc _ 2,t,
      Nat.mul_add,Nat.mul_one,← Nat.mul_assoc _ 3 x,Nat.mul_assoc (2^i) _ 3,
      ← Nat.pow_succ,show (H-(v+1)).succ=H-v by omega]
  omega

theorem intervalo (ok : valida H f=true) (lim : i+j≤H) (a : Tramo i v x j y w) :
    sitio H i v x ≤ sitio H (i+j) w y ∧
    sitio H (i+j) w y ≤ sitio H i v x+f v := by
  induction j generalizing i x v with
  | zero =>
    have e : x=y := a.llega
    have p : v=w := by simpa [peso] using a.impares
    simp [e,p]
  | succ j ih =>
    have u := ih (i:=i+1) (by omega) (siguiente a)
    have r := incremento (x:=x) ok (by omega) a.bajo (inicio a)
    rw [show i+(j+1)=i+1+j by omega]
    omega

-- Una lista de sitios en progresión. La pendiente ternaria se mantiene
-- proporcional a 3^v después de elegir cada bit.
def alza (b v x k : Nat) := x+3^(v+b)*k

theorem proximo {b k a : Nat} (s : Tramo i v (alza b v x (a+2*k)) (j+1) y w) :
    Tramo (i+1) (v+alza b v x a%2)
      (alza b (v+alza b v x a%2) (T (alza b v x a)) k) j y w := by
  let z := alza b v x a
  have eq : alza b v x (a+2*k)=z+2*(3^(v+b)*k) := by
    unfold z alza
    rw [Nat.mul_add,Nat.add_assoc,Nat.mul_left_comm (3^_) 2]
  have paso := siguiente s
  have par : alza b v x (a+2*k)%2=z%2 := by rw [eq]; omega
  have e : T (alza b v x (a+2*k))=alza b (v+z%2) (T z) k := by
    rw [eq]
    have r := (alzar 1 z (3^(v+b)*k)).1
    change T (z+2*(3^(v+b)*k))=T z+3^peso 1 z*(3^(v+b)*k) at r
    rw [r,show peso 1 z=z%2 by simp [peso],← Nat.mul_assoc,← Nat.pow_add]
    unfold alza
    rw [show z%2+(v+b)=v+z%2+b by omega]
  rw [par,e] at paso
  exact paso

theorem traslada {b k : Nat} (h : v≤H) :
    sitio H i v (alza b v x k)=sitio H i v x + 2^i*3^(H+b)*k := by
  unfold sitio alza
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_assoc (2^i) _ (3^_),← Nat.pow_add,
      show H-v+(v+b)=H+b by omega]

end Deriva
#print axioms Deriva.intervalo
#print axioms Deriva.proximo
