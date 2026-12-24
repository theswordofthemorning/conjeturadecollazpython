import CodexBAvocetasRamasDeCerosYOrbitasInyectivas

/- Codex B · R1361 · Avocetas. En una órbita inyectiva la diferencia entre los relojes queda determinada por los orígenes. -/
namespace CodexBAvocetasElDesfaseDeUnaLlegada
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x limite_x)
open CodexBAvocetasElMenorPuntoDisponible (Minimo candidato elige acotado)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente permanece extrae)
open CodexBAvocetasUnaRepeticionDescartaLaRama (libre inyectiva)
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (rama fuga dual)

theorem desfase (v : Libre n) (h : iterar k x=iterar d n) (g : iterar j x=iterar m n) :
    d+j=m+k := by
  have b : iterar (d+j) n=iterar (m+k) n := by
    rw [sumar,sumar m k,←h,←g,←sumar,←sumar,add_comm k j]
  exact v b

theorem fecha (v : Libre n) (l : Alcanza (iterar t n) x) (h : iterar k x=iterar d n) :
    t+k≤d := by
  obtain ⟨m,j,a,b⟩ := l
  rw [←sumar] at b
  have e := desfase v h b
  omega

theorem agota (v : Libre n) (x : ℕ) :
    ∃d, ∀t≥d, ¬Alcanza (iterar t n) x := by
  by_cases h : Alcanza n x
  · obtain ⟨d,k,_,a⟩ := h
    refine ⟨d+1,fun t l b=>?_⟩
    have := fecha v b a
    omega
  refine ⟨0,fun t _ b=>h (encadena ?_ b)⟩
  exact ⟨t,0,Nat.zero_le _,by rw [iterar]⟩

theorem finitos (v : Libre n) (M : ℕ) :
    ∃d, ∀t≥d, ∀x≤M, ¬Alcanza (iterar t n) x := by
  induction M with
  | zero =>
    obtain ⟨d,h⟩ := agota v 0
    exact ⟨d,fun t l x a=>by rw [show x=0 by omega];exact h t l⟩
  | succ M ih =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨e,b⟩ := agota v (M+1)
    refine ⟨max d e,fun t l x u=>?_⟩
    rcases eq_or_lt_of_le u with a|a
    · rw [a]
      exact b t (by omega)
    exact h t (by omega) x (by omega)

end CodexBAvocetasElDesfaseDeUnaLlegada
#print axioms CodexBAvocetasElDesfaseDeUnaLlegada.desfase
#print axioms CodexBAvocetasElDesfaseDeUnaLlegada.fecha
#print axioms CodexBAvocetasElDesfaseDeUnaLlegada.agota
#print axioms CodexBAvocetasElDesfaseDeUnaLlegada.finitos
