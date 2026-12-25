import CodexBAvocetasSieteIdentidadesEnUnSoloOrigen

/- Codex B · R2123 · Avocetas. En toda sucesión aritmética de
traslaciones de un origen impar se alcanza una regla en la fila
inicial. La precisión necesaria depende del paso de traslación. -/
namespace CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (cancela)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (positivo)
open CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija (cola)
open CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso (rapida suficiente)

variable {x C D M q h U : ℕ}

theorem resto (c : C%3≠0) (a : q<3^h) :
    ∃b>0,∃z,C*b=q+3^h*z := by
  obtain ⟨b,p,g⟩ := cancela c h (3^h-q)
  obtain ⟨z,e⟩ := g 0
  simp only [mul_zero,zero_add] at e
  cases z with
  | zero => rw [mul_zero] at e; omega
  | succ z =>
    rw [Nat.mul_succ] at e
    exact ⟨b,p,z,by omega⟩

theorem alcanzable (l : 1≤D) (o : x%2=1) (p : 0<M) (U : ℕ) :
    ∃V≥U,∃s>0,Unica (x+M*s) D V := by
  obtain ⟨k,C,rfl,c⟩ := separa p
  obtain ⟨q,a,_,_,_,g⟩ := rapida l o (U+k)
  obtain ⟨b,t,z,e⟩ := resto c a
  have u := suficiente l g
  refine ⟨U+k+cola (U+k+1),by omega,2^D*3^U*b,by positivity,?_⟩
  have r : 3^k*C*(2^D*3^U*b)=
      modulo D (U+k)*q+modulo D (U+k+cola (U+k+1))*z := by
    calc
      _ = 2^D*3^(U+k)*(C*b) := by rw [pow_add];ring
      _ = _ := by rw [e,modulo,modulo,pow_add (3:ℕ) (U+k)];ring
  rw [r,←add_assoc]
  exact positivo u le_rfl le_rfl (dvd_mul_right _ _)

end CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones
#print axioms CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones.resto
#print axioms CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones.alcanzable
