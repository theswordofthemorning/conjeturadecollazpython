import CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida

/- Codex B · R1687 · Avocetas. Al variar un solo parámetro en dos progresiones las ramas llegan al mismo destino. Ese destino recorre exactamente una vez todos los residuos de cualquier largo binario. -/
namespace CodexBAvocetasMoverElDestinoSinRomperLaReunion
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)
open CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto (despeja domina previa_sola condicion)
open CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida (perfil hay_cola tipo)

def subir (d u L x t : ℕ) := x+2^d*(3^(L-u)*t)
def salida (L z t : ℕ) := z+3^L*t

theorem conserva (h : Rama d u x z) (l : u≤L) (t : ℕ) :
    Rama d u (subir d u L x t) (salida L z t) := by
  have g : subir d u L x t≡x [MOD 2^d] := Nat.add_mul_mod_self_left ..
  refine ⟨fun i v=>?_,?_,?_⟩
  · rw [decide_pesos.mp g i v]
    exact h.1 i v
  · exact (decide_pesos.mp g d le_rfl).trans h.2.1
  rw [subir,salida,(alzar ..).1,h.2.1,h.2.2,←mul_assoc,←pow_add,Nat.add_sub_of_le l]

theorem ramas (a : Rama d u x z) (b : Rama k v y z) (l : u≤L) (r : v≤L) (t : ℕ) :
    Rama d u (subir d u L x t) (salida L z t) ∧
    Rama k v (subir k v L y t) (salida L z t) :=
  ⟨conserva a l t,conserva b r t⟩

theorem una_vez (a : p<2^h) (b : q<2^h)
    (t : salida L z p ≡ salida L z q [MOD 2^h]) : p=q := by
  have u : Nat.Coprime (2^h) (3^L) := (by decide : Nat.Coprime 2 3).pow h L
  exact (Nat.ModEq.cancel_left_of_coprime u
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl z) t)).eq_of_lt_of_lt a b

theorem libre (L z h w : ℕ) :
    ∃t<2^h,∀m,salida L z (t+2^h*m)≡w [MOD 2^h] := by
  let f := fun t=>salida L z t%2^h
  have p : 0<2^h := by positivity
  have e : Set.SurjOn f ↑(range (2^h)) ↑(range (2^h)) := by
    apply surjOn_of_injOn_of_card_le f _ _ le_rfl
    · exact fun _ _=>mem_range.mpr (Nat.mod_lt _ p)
    intro i a j b g
    exact una_vez (mem_range.mp a) (mem_range.mp b) (z:=z) (L:=L) g
  obtain ⟨t,a,b⟩ := e (mem_range.mpr (Nat.mod_lt w p))
  have g : salida L z t ≡ w [MOD 2^h] := b
  refine ⟨t,mem_range.mp a,fun m=>?_⟩
  exact ((Nat.ModEq.mul_left (3^L)
    (show t+2^h*m≡t [MOD 2^h] from Nat.add_mul_mod_self_left ..)).add_left z).trans g

end CodexBAvocetasMoverElDestinoSinRomperLaReunion
#print axioms CodexBAvocetasMoverElDestinoSinRomperLaReunion.conserva
#print axioms CodexBAvocetasMoverElDestinoSinRomperLaReunion.ramas
#print axioms CodexBAvocetasMoverElDestinoSinRomperLaReunion.una_vez
#print axioms CodexBAvocetasMoverElDestinoSinRomperLaReunion.libre
