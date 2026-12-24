import CodexBElArbolDeLosNumeradores

/- Codex B · R434. Triangulación de Omar. Cada capa se divide en como máximo dos direcciones. El último trito común señala la fecha de la primera V a desfase fijo. -/
namespace CodexBTriangulacionPorCapas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

theorem ultimo (h : a+d≤H) (t : iterar (a+d) x = iterar d y) (b : u<d) :
    PrimeraV x y a (d-u) ↔ junta H x (a+d) y d u ∧ ¬junta H x (a+d) y d (u+1) := by
  have z (v : ℕ) (l : v≤d) : junta H x (a+d) y d v ↔
      iterar (a+(d-v)) x = iterar (d-v) y := by
    rw [uve h (by omega) (by omega) l t,show a+d-v=a+(d-v) by omega]
  rw [z u b.le,z (u+1) b]
  constructor
  · intro e
    exact ⟨e.1,e.2 _ (by omega)⟩
  rintro ⟨e,w⟩
  refine ⟨e,fun i l v=>?_⟩
  obtain ⟨p,r⟩ := Nat.exists_eq_add_of_le (by omega : i≤d-(u+1))
  apply w
  rw [r,←add_assoc,sumar (a+i),sumar i,v]

theorem juntos (h : a+d≤H) (t : iterar (a+d) x = iterar d y) :
    PrimeraV x y a 0 ↔ junta H x (a+d) y d d := by
  rw [uve h (by omega) (by omega) le_rfl t,Nat.add_sub_cancel,Nat.sub_self]
  exact ⟨fun e=>e.1,fun e=>⟨e,by intro i v;omega⟩⟩

theorem bifurca (h : T x=T y) (l : T x=T z) : x=y ∨ x=z ∨ y=z := by
  unfold T at *
  split_ifs at * <;> omega

theorem paso_atras (l : u < i) (x : ℕ) : T (iterar (i-(u+1)) x) = iterar (i-u) x := by
  rw [←paso,show i-(u+1)+1 = i-u by omega]

theorem tres (h : i≤H) (k₁ : j≤H) (k₂ : k≤H)
    (u₀ : u < i) (u₁ : u<j) (u₂ : u<k)
    (v : iterar i x = iterar j y) (w : iterar i x = iterar k z)
    (a : junta H x i y j u) (b : junta H x i z k u) :
    junta H x i y j (u+1) ∨ junta H x i z k (u+1) ∨ junta H y j z k (u+1) := by
  rw [uve h k₁ u₀.le u₁.le v] at a
  rw [uve h k₂ u₀.le u₂.le w] at b
  rw [uve h k₁ u₀ u₁ v,uve h k₂ u₀ u₂ w,uve k₁ k₂ u₁ u₂ (v.symm.trans w)]
  apply bifurca
  · rw [paso_atras u₀,paso_atras u₁,a]
  rw [paso_atras u₀,paso_atras u₂,b]

theorem triangula (t : junta H x i y j u) (l : junta H x i z k u)
    (w : ¬junta H x i y j (u+1)) (a : junta H x i z k (u+1)) :
    junta H y j z k u ∧ ¬junta H y j z k (u+1) :=
  ⟨Int.ModEq.trans (Int.ModEq.symm t) l,fun r=>w (Int.ModEq.trans a (Int.ModEq.symm r))⟩

end CodexBTriangulacionPorCapas
#print axioms CodexBTriangulacionPorCapas.ultimo
#print axioms CodexBTriangulacionPorCapas.juntos
#print axioms CodexBTriangulacionPorCapas.bifurca
#print axioms CodexBTriangulacionPorCapas.paso_atras
#print axioms CodexBTriangulacionPorCapas.tres
#print axioms CodexBTriangulacionPorCapas.triangula
