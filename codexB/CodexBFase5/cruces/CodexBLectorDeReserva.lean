import CodexBReservaMinima

/- Codex B · Prueba ejecutable por restos. Se consultan las
   dieciocho bases y las noventa y cinco clases del destino. -/
namespace CodexBLectorDeReserva
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBCortesCriticos (critico criterio)
open CodexBClasesCriticas (clases pertenece)
open CodexBTestigosDeDieciocho (es)
open CodexBMayorPorPunto (B forma ficha)
open CodexBTarjetas45 (Ficha finales fin datos)
open CodexBBastanDieciocho (elegida)
open CodexBReservaMinima (reserva)
open CodexBSemillaLigera (tabla tabla_ok)
open CodexBArranque (P)
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes tabla clases finales
variable {w z n : ℕ} {a : Ficha}

def bloque (w : ℕ) := finales.any fun a=>w%B==a.w 0
def critica (z : ℕ) := !es z && clases.any fun a=>z%3^a.2==a.1
def usa (w : ℕ) := bloque w && critica (iterar 44 w)

theorem menor (f : a∈finales) : a.w 0<B := by
  obtain ⟨_,l,u,_⟩ := datos (ficha f)
  rw [fin f] at u
  rw [Ficha.w,P,mul_zero,add_zero,show B=589824*2^28 by rfl]
  omega

theorem elegido (w : ℕ) : elegida w ↔ ∃ a∈finales, w%B=a.w 0 := by
  constructor
  · rintro ⟨b,f,k,rfl⟩
    exact ⟨b,f,by rw [(forma f k).1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (menor f)]⟩
  rintro ⟨b,f,g⟩
  exact ⟨b,f,w/B,by rw [(forma f _).1,←g,Nat.mod_add_div]⟩

theorem primero (w : ℕ) : bloque w=true ↔ elegida w := by
  simp only [bloque,List.any_eq_true,beq_iff_eq,elegido]

theorem segundo (z : ℕ) : critica z=true ↔ critico z := by
  have a : es z=true ↔ viajero z := by
    refine ⟨CodexBRestriccionDeColor.origen,fun p=>?_⟩
    rw [es,tabla_ok]
    exact CodexBNadieAntesDe16.presente p
  rw [critica,criterio,Bool.and_eq_true,Bool.not_eq_true',←a]
  cases es z <;> simp [pertenece]

theorem lector (w : ℕ) : usa w=true ↔ reserva w := by
  rw [usa,Bool.and_eq_true,primero,segundo]
  rfl

end CodexBLectorDeReserva
#print axioms CodexBLectorDeReserva.elegido
#print axioms CodexBLectorDeReserva.segundo
#print axioms CodexBLectorDeReserva.lector
