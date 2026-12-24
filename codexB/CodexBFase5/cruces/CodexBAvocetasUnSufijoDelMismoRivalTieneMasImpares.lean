import CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme

/- Codex B · R1991 · Avocetas. Se fija el rival que llega. Si estaba por debajo de la visita alineada, hay un primer sufijo leído hacia atrás en el que lleva un impar más. El bit que provoca el cruce es par en la guía. -/
namespace CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala parte limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla tramo ultimo valor orden uno avance)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (cola)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (propia inversa_final)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (visita)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior perfil bajo Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFirmaDelSufijo (partes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}

def Cruza (d n k x L : ℕ) := L<k ∧ tramo d (L+1) n<tramo k (L+1) x ∧
  ∀i≤L,tramo k i x≤tramo d i n

theorem alguno (e : iterar k x=iterar d n) (l : k≤d) (a : x<ultimo d k n) :
    ∃i≤k,tramo d i n<tramo k i x := by
  by_contra! b
  have q := orden e le_rfl l (fun _ p=>b _ p.le)
  have v := Nat.pow_le_pow_right (by decide : 0<3) (b k le_rfl)
  have z : ultimo k k x=x := by rw [ultimo,Nat.sub_self,iterar]
  have f : dobla (ultimo k k x)<dobla (ultimo d k n) := by rw [z];unfold dobla;omega
  exact (Nat.mul_lt_mul_of_le_of_lt v f (by positivity)).not_ge q

theorem minimo_cruce (e : iterar k x=iterar d n) (l : k≤d) (a : x<ultimo d k n) :
    ∃L,Cruza d n k x L := by
  classical
  have g := alguno e l a
  have u := Nat.find_spec g
  have v : ∀i<Nat.find g,¬(i≤k ∧ tramo d i n<tramo k i x) := fun _ h=>Nat.find_min g h
  generalize Nat.find g=i at u v
  cases i with
  | zero => simp [tramo,peso] at u
  | succ L =>
    refine ⟨L,u.1,u.2,fun i p=>le_of_not_gt fun t=>?_⟩
    exact v i (by omega : i<L+1) ⟨by omega,t⟩

theorem cuenta (b : L<d) (n : ℕ) :
    tramo d (L+1) n=tramo d L n+ultimo d (L+1) n%2 := by
  rw [tramo,peso,uno b,tramo,add_comm]

theorem cruza (l : k≤d) (h : Cruza d n k x L) :
    tramo d L n=tramo k L x ∧ ultimo d (L+1) n%2=0 ∧ ultimo k (L+1) x%2=1 := by
  obtain ⟨p,t,u⟩ := h
  rw [cuenta (p.trans_le l),cuenta p] at t
  have a := u _ le_rfl
  omega

end CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares
#print axioms CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.alguno
#print axioms CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.minimo_cruce
#print axioms CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.cuenta
#print axioms CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.cruza
