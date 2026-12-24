import CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos

/- Codex B · R1915 · Avocetas. Para una distancia fija se puede elegir la primera reunión, el origen en un bloque binario y la fase entre las inversas de sus visitas. -/
namespace CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (mas_peso diferencia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo ordenadas cota sube gasta)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia factoriza identidad presupuesto cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (al_mismo_peso menos_de_tres Rota distintas por_bits)
open CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos (una bloque bloques corto)

theorem primera (w : Franja α L n) (h : Paralela L n (n+j)) :
    ∃i≤L,Franja α i n ∧ Paralela i n (n+j) ∧ Rota i n (n+j) := by
  classical
  have e : ∃i,Junta i n j := ⟨L,h.1,h.2.1⟩
  have v := Nat.find_spec e
  have t := Nat.find_min' e (show Junta L n j from ⟨h.1,h.2.1⟩)
  exact ⟨Nat.find e,t,⟨w.1,w.2.1,fun _ l=>w.2.2 _ (l.trans t)⟩,
    ⟨v.1,v.2,fun _ l=>h.2.2 _ (l.trans t)⟩,fun _ l a b=>Nat.find_min e l ⟨b,a⟩⟩

theorem recortada (h : Falla j) (b : 3*j≤2^B) :
    ∃L<18*j*(B+1),Caso j L := by
  obtain ⟨L,a,α,n,w,z⟩ := h
  obtain ⟨i,_,p,q,r⟩ := primera w z
  exact ⟨i,corto p q r (by omega) b,a,α,n,p,q⟩

theorem reducida (w : Franja α L n) (h : Paralela L n (n+j))
    (v : n≡x [MOD 2^L]) : Franja α L x ∧ Paralela L x (x+j) := by
  have t := CodexBAvocetasUnaPalabraParaCadaListaDePesos.decide_pesos.mp v
  have p := CodexBAvocetasUnaPalabraParaCadaListaDePesos.decide_pesos.mp (v.add_right j)
  have z : Franja α L x := by
    refine ⟨w.1,w.2.1,fun i l=>?_⟩
    rw [show inversa i x=inversa i n by rw [inversa,inversa,t i l]]
    exact w.2.2 i l
  have a := (CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.misma (j:=j) w z le_rfl).mp ⟨h.1,h.2.1⟩
  exact ⟨z,a.1,a.2,fun i l=>by rw [←t i l,←p i l];exact h.2.2 _ l⟩

theorem representada (w : Franja α L n) : ∃i≤L,Franja (inversa i n) L n := by
  have t : (range (L+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,u,z⟩ := exists_max_image _ (fun i=>inversa i n) t
  have l : i≤L := Nat.le_of_lt_succ (mem_range.mp u)
  have p := (w.2.2 i l).1
  refine ⟨i,l,?_,p.trans_lt w.2.1,fun k a=>
    ⟨z k (mem_range.mpr (by omega)),p.trans_lt (w.2.2 k a).2⟩⟩
  simpa [inversa,peso] using z 0 (mem_range.mpr (by omega))

theorem localiza (b : 3*j≤2^B) :
    Falla j ↔ j%6=4 ∧ ∃L<18*j*(B+1),∃x<2^L,∃i≤L,
      Franja (inversa i x) L x ∧ Paralela L x (x+j) := by
  constructor
  · intro h
    obtain ⟨L,t,a,α,n,w,z⟩ := recortada h b
    obtain ⟨p,q⟩ := reducida w z (Nat.mod_modEq n (2^L)).symm
    obtain ⟨i,l,g⟩ := representada p
    exact ⟨a,L,t,n%2^L,Nat.mod_lt _ (by positivity),i,l,g,q⟩
  rintro ⟨a,L,_,x,_,i,_,w,z⟩
  exact ⟨L,a,_,x,w,z⟩

end CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos
#print axioms CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.primera
#print axioms CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.recortada
#print axioms CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.reducida
#print axioms CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.representada
#print axioms CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.localiza
