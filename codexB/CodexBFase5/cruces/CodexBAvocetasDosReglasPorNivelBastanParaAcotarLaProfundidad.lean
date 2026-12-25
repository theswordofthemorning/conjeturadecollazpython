import CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas

/- Codex B · R2149 · Avocetas. Con hasta dos reglas por nivel más
dos, toda clase de la última profundidad tiene una regla eventual.
En el sentido contrario basta una regla por cada clase. -/
namespace CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre positivo sitio Alguna desplaza)
open CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas (exacta una junta)

def Nivel (x D U m : ℕ) := ∀t,Alguna (sitio x D U t) D (U+m)

variable {x D U t n m : ℕ}

theorem reparte (g : Alguna x D U) (m : ℕ) : Nivel x D U m := by
  obtain ⟨u,h⟩ := g
  intro t
  refine ⟨u,?_⟩
  have e : sitio (sitio x D U t) D (U+m) u =
      sitio x D U u+modulo D U*(t+(3^m-1)*u) := by
    unfold sitio modulo
    have w : 0 < (3:ℕ)^m := by positivity
    have b : (3:ℕ)^m = 1+(3^m-1) := by omega
    rw [pow_add]
    conv_lhs => rw [b]
    ring
  rw [e]
  exact CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.positivo h
    le_rfl (Nat.le_add_right ..) (dvd_mul_right _ _)

theorem parte (h : Nivel x D U (m+1)) (r : ℕ) :
    Nivel (sitio x D U r) D (U+1) m := by
  intro t
  rw [desplaza,show U+1+m=U+(m+1) by omega]
  exact h _

theorem cabe (g : Cubre x D U n) (l : n≤2*m+2) : Nivel x D U m := by
  induction m generalizing x U n with
  | zero =>
    obtain ⟨_,e|⟨i,j,k,w,p,q,r⟩⟩ := exacta.mp g
    · exact reparte e _
    have := positivo p
    have := positivo q
    have := positivo r
    omega
  | succ m ih =>
    obtain ⟨_,e|⟨i,j,k,w,p,q,r⟩⟩ := exacta.mp g
    · exact reparte e _
    have := positivo p
    have := positivo q
    have := positivo r
    have a := ih p (by omega)
    have b := ih q (by omega)
    have c := ih r (by omega)
    intro t
    obtain ⟨d,v,z⟩ : ∃d<3,∃u,t=d+3*u :=
      ⟨t%3,Nat.mod_lt _ (by decide),t/3,(Nat.mod_add_div ..).symm⟩
    obtain ⟨u,rfl⟩ := z
    rw [←desplaza,show U+(m+1)=U+1+m by omega]
    interval_cases d
    · exact a u
    · exact b u
    · exact c u

theorem cubre (g : Nivel x D U m) : Cubre x D U (3^m) := by
  induction m generalizing x U with
  | zero =>
    have h := g 0
    simp only [sitio,mul_zero,add_zero] at h
    exact una h (by decide)
  | succ m ih =>
    exact junta (by rw [pow_succ];omega : 3^m+3^m+3^m≤3^(m+1))
      (ih (parte g 0)) (ih (parte g 1)) (ih (parte g 2))

end CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad
#print axioms CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.reparte
#print axioms CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.parte
#print axioms CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.cabe
#print axioms CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.cubre
