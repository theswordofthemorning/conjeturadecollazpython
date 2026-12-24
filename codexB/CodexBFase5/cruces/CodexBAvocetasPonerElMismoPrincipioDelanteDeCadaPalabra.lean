import CodexBAvocetasLosTresUltimosLargosA256Bits

/- Codex B · R1760 · Avocetas. Al fijar el prefijo, se conserva todo el sufijo de paridades y se recupera su resto. -/
namespace CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia todas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (diferente)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia subaditivo)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}

theorem peso_final (l : j≤h) (i x y : ℕ) :
    peso (i+j) (junta i h x y)=peso i x+peso j y := by
  rw [suma,inicial le_rfl,ultimo l]

theorem paridad (l : j<h) (i x y : ℕ) :
    iterar (i+j) (junta i h x y)%2=iterar j y%2 := by
  have t := peso_final (show j+1≤h by omega) i x y
  rw [←add_assoc,partes,partes j,peso_final l.le] at t
  omega

theorem distintos (u : y<2^h) (v : z<2^h) (i x : ℕ) :
    junta i h x y=junta i h x z ↔ y=z := by
  refine ⟨fun w=>?_,by rintro rfl;rfl⟩
  have a := (arma i h x y).2.2
  rw [w,(arma i h x z).2.2,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at a
  exact a.symm

theorem primera (w : Ras i x) (h y : ℕ) : Ras i (junta i h x y) := by
  intro j l
  exact (inicial l ..).trans (w j l)

theorem restaura (w : Ras i x) (p : Ras i z) (v : z<2^(i+h)) :
    ∃y<2^h,junta i h x y=z := by
  have c := CodexBAvocetasUnaPalabraParaCadaListaDePesos.mismo_resto
    (d:=i) (a:=x) (b:=z) (fun j l=>(w j l).trans (p j l).symm)
  refine ⟨iterar i z%2^h,Nat.mod_lt _ (by positivity),?_⟩
  apply CodexBAvocetasSepararDosPalabrasDeParidades.separa (arma ..).1 v
  simp only [CodexBAvocetasSepararDosPalabrasDeParidades.parte,(arma ..).2.1,(arma ..).2.2,
    Nat.mod_mod,show x%2^i=z%2^i from c]

end CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra
#print axioms CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.peso_final
#print axioms CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.paridad
#print axioms CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.distintos
#print axioms CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.primera
#print axioms CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.restaura
