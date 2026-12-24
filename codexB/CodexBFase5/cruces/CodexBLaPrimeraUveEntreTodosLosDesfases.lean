import CodexBTriangulacionPorCapas

/- Codex B · R435. Al alinear las primeras entradas al 2, la última capa compartida da el encuentro mínimo simultáneamente en las dos coordenadas entre todos los desfases. -/
namespace CodexBLaPrimeraUveEntreTodosLosDesfases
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
open CodexBUnaCoordenadaParaTodasLasUves (clave junta equivale misma_capa uve ramas cambio_escala)
open CodexBElArbolDeLosNumeradores (etiqueta numeradores trunca retrocede)
open CodexBTriangulacionPorCapas (ultimo juntos bifurca paso_atras triangula)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

def Comun (x y i j : ℕ) :=
  iterar i x = iterar j y ∧ ∀ a b, iterar a x = iterar b y → i≤a ∧ j≤b

theorem lleva (g : Entrada x i) (a : ℕ) : Entrada (iterar a x) (i-a) := by
  constructor
  · rcases le_total a i with w|w
    · rw [←sumar,Nat.add_sub_of_le w]
      exact g.1
    have f : ∀ j, iterar (i+j) x=1 ∨ iterar (i+j) x=2 := by
      intro j
      induction j with
      | zero => rw [add_zero];exact g.1
      | succ j ih =>
        rw [←add_assoc,paso]
        rcases ih with t|t <;> rw [t,T] <;> decide
    rw [Nat.sub_eq_zero_of_le w,iterar]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le w
    exact f _
  intro t h
  rw [←sumar]
  exact g.2 _ (by omega)

theorem alinea (g : Entrada x i) (t : Entrada y j) (w : iterar a x = iterar b y) :
    i-a=j-b := by
  have z := lleva g a
  rw [w] at z
  exact CodexBLaEntradaPorElCuatro.unica z (lleva t b)

theorem minima (g : Entrada x i) (t : Entrada y j) (h : i≤H) (l : j≤H)
    (w : iterar i x = iterar j y) (v : u ≤ i) (z : u≤j) :
    Comun x y (i-u) (j-u) ↔ junta H x i y j u ∧
      ∀ k, k ≤ i → k≤j → junta H x i y j k → k≤u := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(uve h l v z w).mpr a,?_⟩
    intro k p q s
    have e := b _ _ ((uve h l p q w).mp s)
    omega
  rintro ⟨a,b⟩
  refine ⟨(uve h l v z w).mp a,?_⟩
  intro p q e
  have r := alinea g t e
  by_cases y₀ : i-p=0
  · omega
  have f : junta H x i y j (i-p) := by
    rw [uve h l (by omega) (by omega) w,show i-(i-p)=p by omega,show j-(i-p)=q by omega]
    exact e
  have c := b _ (by omega) (by omega) f
  omega

theorem acorta (a : junta H x i y j v) (t : u≤v) : junta H x i y j u :=
  Int.ModEq.of_dvd (pow_dvd_pow _ t) a

theorem corte (g : Entrada x i) (t : Entrada y j) (h : i≤H) (l : j≤H)
    (w : iterar i x = iterar j y) (v : u ≤ i) (z : u≤j) :
    Comun x y (i-u) (j-u) ↔ junta H x i y j u ∧
      (u = i ∨ u=j ∨ ¬junta H x i y j (u+1)) := by
  rw [minima g t h l w v z]
  apply and_congr_right
  intro _
  constructor
  · intro f
    by_cases a : u = i ∨ u=j
    · tauto
    exact Or.inr (Or.inr (fun e=>by have := f _ (by omega) (by omega) e;omega))
  rintro (r|r|r) k p q e
  · omega
  · omega
  exact le_of_not_gt (fun f=>r (acorta e f))

end CodexBLaPrimeraUveEntreTodosLosDesfases
#print axioms CodexBLaPrimeraUveEntreTodosLosDesfases.lleva
#print axioms CodexBLaPrimeraUveEntreTodosLosDesfases.alinea
#print axioms CodexBLaPrimeraUveEntreTodosLosDesfases.minima
#print axioms CodexBLaPrimeraUveEntreTodosLosDesfases.acorta
#print axioms CodexBLaPrimeraUveEntreTodosLosDesfases.corte
