import CodexBAvocetasLaVueltaCubreTodasLasParejas

/- Codex B · R973 · Avocetas. Sin salidas durante N pasos, el desacuerdo y su bit siguen el recorrido previsto hasta N inclusive. Un bloque completo cubre todas las parejas reducidas y vuelve al mismo desacuerdo. -/
namespace CodexBAvocetasUnaVueltaSinSalidas
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale tres una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasLosTresDigitosDeUnaVuelta (Flecha escala)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto origen coincide flecha)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasLaVueltaCubreTodasLasParejas (todas cubre distintas)
def Limpia (f : Fila) (c B z n : ℕ) :=
  ∀ i<n, ¬Sale f (3^i*c) B (vuelta B z i)

def Persiste (f : Fila) (c B z : ℕ) :=
  ∀ i, ¬Sale f (3^i*c) B (vuelta B z i)

def Cambio (f : Fila) (c B x : ℕ) :=
  h f (c*x)≠h f (c*(x+B))

theorem conserva (u : Respeta f) (o : B%2=1) (v : 0<c) (p : Distinta f c B z)
    (t : Limpia f c B z n) (a : i≤n) :
    Distinta f (3^i*c) B (vuelta B z i) ∧
    h f (3^i*c*vuelta B z i)=h f (c*z) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact ⟨p,rfl⟩
  | succ i ih =>
    obtain ⟨l,b⟩ := ih (by omega)
    have e := avanza u o (by positivity) l (t i a)
    rw [pow_succ',mul_assoc,paso]
    exact ⟨e.1,e.2.trans b⟩

theorem bloque (u : Respeta f) (d : 3∣3^k) (v : 0<c) (p : Distinta f c (3^k) z)
    (t : Limpia f c (3^k) z (2*3^k)) :
    (Distinta f (3^(2*3^k)*c) (3^k) z ∧ h f (3^(2*3^k)*c*z)=h f (c*z)) ∧
    ∀ x, x%3≠0 → x<2*3^k → ∃ i<2*3^k, Cambio f (3^i*c) (3^k) x := by
  constructor
  · have h := conserva u (impar_D _) v p t le_rfl
    rwa [(regreso p.1 _).mpr (dvd_refl _)] at h
  intro x b a
  obtain ⟨i,j,r⟩ := cubre d p.1 b a
  exact ⟨i,j,by rw [←r];exact activa d (conserva u (impar_D _) v p t j.le).1⟩

theorem rompe (u : Respeta f) (d : 3∣3^k) (v : 0<c) (p : Distinta f c (3^k) z)
    (b : x%3≠0) (a : x<2*3^k) (h : ∀ i<2*3^k, ¬Cambio f (3^i*c) (3^k) x) :
    ∃ i<2*3^k, Sale f (3^i*c) (3^k) (vuelta (3^k) z i) := by
  by_contra! t
  obtain ⟨i,j,q⟩ := (bloque u d v p t).2 x b a
  exact h i j q

end CodexBAvocetasUnaVueltaSinSalidas
#print axioms CodexBAvocetasUnaVueltaSinSalidas.conserva
#print axioms CodexBAvocetasUnaVueltaSinSalidas.bloque
#print axioms CodexBAvocetasUnaVueltaSinSalidas.rompe
