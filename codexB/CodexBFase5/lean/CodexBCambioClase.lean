import CodexBVueltasAfines
import CodexBProgresionesL

/- Codex B · Elegir la clase después de fijar el árbol entero.
   Todas las posiciones mantienen tantos bits y tritos como se pida. -/
namespace CodexBCambioClase
open Salidas CodexBArbolCima CodexBCopia CodexBCertificadoLocal
open CodexBMarcasAltura CodexBProgresionCopia CodexBRecorrido CodexBFila
open IgualdadIdentitaria CodexBProgresionesL CodexBPrimerExceso
variable {x K H b c u y : ℕ} {f : ℕ → ℕ}

theorem misma (p : Zona b x) (t : Zona b y) : Identicos x y := by
  obtain ⟨i,h,_⟩ := hasta p
  obtain ⟨j,g,_⟩ := hasta t
  exact (CodexBIdentidad.shortcut x y).mpr ⟨i,j,h.trans g.symm⟩

theorem cada_clase (w : Modelo K H x) :
    ∃ b, Cierra b x ∧ ∀ u, 0<u → ∀ N R S : ℕ, ∃ c f,
      Copia b c f ∧ Cierra c (f x) ∧
      ∀ z, Zona b z → N<f z ∧ f z ≡ z [MOD 2^R*3^S] ∧ Identicos u (f z) := by
  obtain ⟨b,A,q,a,h,p⟩ := traslada w
  refine ⟨b,q,?_⟩
  intro u e N R S
  obtain ⟨v,l,g,_⟩ := cualquier_clase w.1 (J:=K+1+R) (K:=H+S)
    (by omega) (by have := w.2.1;omega) e N
  let t := 2^R*3^S*v
  have j : 2^(K+1+R)*3^(H+S)*v=Modulo K H*t := by
    unfold t Modulo
    rw [pow_add,pow_add]
    ring
  rw [j] at g
  obtain ⟨c,f,r,s,k,m⟩ := p t
  rw [←k] at s g
  refine ⟨c,f,r,s,?_⟩
  intro z d
  refine ⟨?_,?_,identicos_trans g (misma s.2.1 (r.envia d))⟩
  · obtain ⟨i,b1,b2⟩ := fecha w.2.1 h d
    rw [m _ _ d b1.le b2.1]
    have u1 : v≤t := Nat.le_mul_of_pos_left _ (by positivity)
    have u2 : t≤CodexBTraslado.paso H i z*A*t :=
      Nat.le_mul_of_pos_left _ (by unfold CodexBTraslado.paso;positivity)
    omega
  obtain ⟨i,b1,b2⟩ := fecha w.2.1 h d
  rw [m _ _ d b1.le b2.1]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ v) _

end CodexBCambioClase
#print axioms CodexBCambioClase.misma
#print axioms CodexBCambioClase.cada_clase
