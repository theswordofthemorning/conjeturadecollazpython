import CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo

/- Codex B · R1501 · Avocetas. Si cada predicado evita una subprogresión en cualquier progresión, una lista finita de ellos evita alguna progresión común. -/
namespace CodexBAvocetasHuecosDeUnaFamiliaFinita
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (socio)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa fija unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open CodexBAvocetasUnaSubprogresionEnteraPierde (Huecos rivales huecos)
variable {f₀ g₀ : ℕ → Prop} {R₀ : Finset (ℕ → Prop)}

theorem hereda (t : Huecos f₀) (h : ∀n,g₀ n → f₀ n) : Huecos g₀ := by
  intro A p B
  obtain ⟨C,q,D,u⟩ := t A p B
  exact ⟨C,q,D,fun j a=>u j (h _ a)⟩

theorem compone (t : Huecos f₀) (l : 0<a) (r : ℕ) : Huecos (fun n=>f₀ (a*n+r)) := by
  intro A p B
  obtain ⟨C,q,D,u⟩ := t (a*A) (by positivity) (a*B+r)
  refine ⟨C,q,D,fun j h=>u j ?_⟩
  change f₀ (a*(A*(C*j+D)+B)+r) at h
  rwa [mul_add a,←mul_assoc a A,add_assoc] at h

theorem comun (u : ∀f∈R₀,Huecos f) :
    ∃A>0,∃B,∀f∈R₀,∀n,¬f (A*n+B) := by
  classical
  induction R₀ using Finset.induction_on with
  | empty => exact ⟨1,by decide,0,by simp⟩
  | @insert f r _ ih =>
    obtain ⟨A,p,B,h⟩ := ih (fun g l=>u g (mem_insert_of_mem l))
    obtain ⟨C,q,D,t⟩ := u f (mem_insert_self ..) A p B
    refine ⟨A*C,by positivity,A*D+B,fun g a n=>?_⟩
    rw [←add_assoc,mul_assoc,←mul_add]
    rcases mem_insert.mp a with rfl|b
    · exact t n
    exact h _ b _

end CodexBAvocetasHuecosDeUnaFamiliaFinita
#print axioms CodexBAvocetasHuecosDeUnaFamiliaFinita.hereda
#print axioms CodexBAvocetasHuecosDeUnaFamiliaFinita.compone
#print axioms CodexBAvocetasHuecosDeUnaFamiliaFinita.comun
