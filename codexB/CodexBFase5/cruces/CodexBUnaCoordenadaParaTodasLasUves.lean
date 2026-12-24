import CodexBCuantosPasosSeCancelan

/- Codex B · R432. Una coordenada por rama basta para leer las V de cualquier grupo que llega al mismo vértice. El desfase queda incorporado al alinear los extremos. -/
namespace CodexBUnaCoordenadaParaTodasLasUves
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
open CodexBCuantosPasosSeCancelan (recta tritos misma cancela cola)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

def clave (H x d : ℕ) : ℤ := 8^(H-d)*tinta d x

def junta (H x i y j u : ℕ) := clave H x i ≡ clave H y j [ZMOD 3^u]

theorem iguala (h : i≤H) (l : j≤H) (x y : ℕ) :
    8^(i+j)*(clave H y j-clave H x i)=8^H*cruce x y i j := by
  have a : (8:ℤ)^(i+j)*8^(H-j)=8^H*8^i := by
    rw [←pow_add,←pow_add,show i+j+(H-j)=H+i by omega]
  have b : (8:ℤ)^(i+j)*8^(H-i)=8^H*8^j := by
    rw [←pow_add,←pow_add,show i+j+(H-i)=H+j by omega]
  unfold clave cruce
  rw [mul_sub,←mul_assoc,←mul_assoc _ _ (tinta i x),a,b]
  ring

theorem equivale (h : i≤H) (l : j≤H) :
    junta H x i y j u ↔ (3:ℤ)^u∣cruce x y i j := by
  rw [junta,Int.modEq_iff_dvd]
  constructor
  · intro t
    have z := dvd_mul_of_dvd_right t ((8:ℤ)^(i+j))
    rw [iguala h l] at z
    exact separa.symm.pow.dvd_of_dvd_mul_left z
  intro t
  have z := dvd_mul_of_dvd_right t ((8:ℤ)^H)
  rw [←iguala h l] at z
  exact separa.symm.pow.dvd_of_dvd_mul_left z

theorem misma_capa (h : i≤H) (l : j≤H) (a : u ≤ i) (b : u≤j) :
    junta H x i y j u ↔ iterar (i-u) x ≡ iterar (j-u) y [MOD 2^u] := by
  rw [equivale h l]
  have t := tritos x y (i-u) (j-u) u
  rwa [Nat.sub_add_cancel a,Nat.sub_add_cancel b] at t

theorem uve (h : i≤H) (l : j≤H) (a : u ≤ i) (b : u≤j)
    (w : iterar i x = iterar j y) :
    junta H x i y j u ↔ iterar (i-u) x = iterar (j-u) y := by
  rw [equivale h l,cola a b w]

theorem ramas (h : i≤H) (l : j≤H) (a : u ≤ i) (b : u≤j) :
    (iterar i x = iterar j y ∧ junta H x i y j u) ↔
    iterar (i-u) x = iterar (j-u) y := by
  refine ⟨fun ⟨w,t⟩=>(uve h l a b w).mp t,fun t=>?_⟩
  have z := congrArg (iterar u) t
  rw [←sumar,←sumar,Nat.sub_add_cancel a,Nat.sub_add_cancel b] at z
  exact ⟨z,(uve h l a b z).mpr t⟩

theorem cambio_escala (h : i≤H) (l : j≤H) (k : H≤N) :
    junta H x i y j u ↔ junta N x i y j u :=
  (equivale h l).trans (equivale (h.trans k) (l.trans k)).symm

end CodexBUnaCoordenadaParaTodasLasUves
#print axioms CodexBUnaCoordenadaParaTodasLasUves.iguala
#print axioms CodexBUnaCoordenadaParaTodasLasUves.equivale
#print axioms CodexBUnaCoordenadaParaTodasLasUves.misma_capa
#print axioms CodexBUnaCoordenadaParaTodasLasUves.uve
#print axioms CodexBUnaCoordenadaParaTodasLasUves.ramas
#print axioms CodexBUnaCoordenadaParaTodasLasUves.cambio_escala
