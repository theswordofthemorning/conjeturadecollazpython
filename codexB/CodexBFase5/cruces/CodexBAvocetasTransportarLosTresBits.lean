import CodexBAvocetasDividirDentroDeTresPisos

/- Codex B · R970 · Avocetas. Si no hay una salida horizontal en el trío, la nueva terna se obtiene por permutación. La posición distinta y su valor quedan transportados exactamente. -/
namespace CodexBAvocetasTransportarLosTresBits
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
theorem lee (u : Respeta f) (o : B%2=1) (v : 0<c)
    (p : Punto B x) (e : x≡z [MOD B]) (t : ¬Sale f c B z) :
    h f (c*x)=h f (3*c*giro B x) := by
  have m (y : ℕ) (a : 0<y) : h f (c*(2*y))=h f (3*c*y) := by
    rw [show c*(2*y)=2*(c*y) by ring,identidad u (by positivity),mul_assoc]
  have q : 0<x := by have := p.2;omega
  unfold giro
  split
  · exact (congrArg (fun i=>h f (c*i)) (show x=2*(x/2) by omega)).trans (m _ (by omega))
  have d : h f (c*x)=h f (c*(x+3*B)) :=
    Classical.byContradiction fun g=>t ⟨x,p,e,by omega,g⟩
  exact d.trans ((congrArg (fun i=>h f (c*i)) (show x+3*B=2*((x+3*B)/2) by omega)).trans
    (m _ (by omega)))

theorem avanza (u : Respeta f) (o : B%2=1) (v : 0<c)
    (p : Distinta f c B z) (t : ¬Sale f c B z) :
    Distinta f (3*c) B (giro B z) ∧ h f (3*c*giro B z)=h f (c*z) := by
  have l := lee u o v p.1 (Nat.ModEq.refl z) t
  refine ⟨⟨queda o p.1,?_⟩,l.symm⟩
  intro y a b n
  obtain ⟨x,r,rfl⟩ := origen o a
  have q := coincide o b
  rw [←l,←lee u o v r q t]
  exact p.2 x r q (fun e=>n (congrArg (giro B) e))

theorem alternativa (u : Respeta f) (o : B%2=1) (v : 0<c) (p : Distinta f c B z) :
    (∃ y, Distinta f c (3*B) y ∧ y≡z [MOD B]) ∨
    (Distinta f (3*c) B (giro B z) ∧ h f (3*c*giro B z)=h f (c*z)) := by
  by_cases t : Sale f c B z
  · exact Or.inl (sale t)
  exact Or.inr (avanza u o v p t)

end CodexBAvocetasTransportarLosTresBits
#print axioms CodexBAvocetasTransportarLosTresBits.lee
#print axioms CodexBAvocetasTransportarLosTresBits.avanza
#print axioms CodexBAvocetasTransportarLosTresBits.alternativa
