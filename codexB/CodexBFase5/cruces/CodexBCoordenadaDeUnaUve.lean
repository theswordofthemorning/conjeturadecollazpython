import CodexBCopiaDeUnGrupo
import CodexBPrefijoDeOnce

/- Codex B · Una coordenada racional relativa al viajero de referencia.
   La unidad es ese viajero. Cada miembro tiene una coordenada y todo
   el orden queda fijado incluso si el grupo no tiene terminal. -/
namespace CodexBCoordenadaDeUnaUve
open CodexBTextoDeUves CodexBRedDeOmar
open CodexBFilasDeLectura (total)
open CodexBRutaAbierta (abre)
open CodexBPrefijoDeOnce (suma)
open CodexBOrdenPorPendientes (sin_plazo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z w a b : ℕ} {L K J : List Pieza} {p q : ℚ}

def escala (L : List Pieza) : ℚ := (2:ℚ)^(14*largo L)/3^total L

def ubica (x y : ℕ) (p : ℚ) :=
  ∃ z L K, lee L x z ∧ lee K y z ∧ p=escala K/escala L

theorem positiva (L : List Pieza) : 0<escala L := by unfold escala;positivity

theorem crece (a : lee L x z) (b : lee K y z) : x<y ↔ escala L<escala K := by
  rw [sin_plazo a b,escala,escala,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem misma (a : lee L x z) (b : lee K x z) : escala L=escala K :=
  le_antisymm (le_of_not_gt fun v=>lt_irrefl _ ((crece b a).mpr v))
    (le_of_not_gt fun v=>lt_irrefl _ ((crece a b).mpr v))

theorem junta (L K : List Pieza) : escala (L++K)=escala L*escala K := by
  rw [escala,escala,escala,(suma L K).1,(suma L K).2,mul_add,pow_add,pow_add]
  exact mul_div_mul_comm _ _ _ _

theorem prolonga (L K J : List Pieza) :
    escala (K++J)/escala (L++J)=escala K/escala L := by
  rw [junta,junta,mul_div_mul_right _ _ (positiva J).ne']

theorem comun (u : Misma x y) : ∃ z L K, lee L x z ∧ lee K y z := by
  obtain ⟨z,_,_,⟨L,_,_,h⟩,K,_,_,g⟩ := u
  exact ⟨z,L,K,h,g⟩

theorem existe : Misma x y ↔ ∃ p, ubica x y p := by
  constructor
  · intro t
    obtain ⟨z,L,K,a,b⟩ := comun t
    exact ⟨_,z,L,K,a,b,rfl⟩
  rintro ⟨_,z,_,_,a,b,_⟩
  exact ⟨z,_,_,abre a,abre b⟩

theorem raiz (x : ℕ) : ubica x x 1 :=
  ⟨x,[],[],rfl,rfl,(div_self (positiva []).ne').symm⟩

theorem lado (a : lee L x y) : Misma x y :=
  existe.mpr ⟨_,y,L,[],a,rfl,rfl⟩

theorem orden (u : ubica x y p) (v : ubica x w q) : y<w ↔ p<q := by
  obtain ⟨a,L,K,f,g,rfl⟩ := u
  obtain ⟨b,M,N,h,k,rfl⟩ := v
  obtain ⟨t,J,O,s,r⟩ := comun (transitiva (simetrica (lado f)) (lado h))
  have j := misma ((concatena L J x t).mpr ⟨a,f,s⟩) ((concatena M O x t).mpr ⟨b,h,r⟩)
  rw [←prolonga L K J,←prolonga M N O,j,div_lt_div_iff_of_pos_right (positiva _)]
  exact crece ((concatena K J y t).mpr ⟨a,g,s⟩) ((concatena N O w t).mpr ⟨b,k,r⟩)

theorem igual (u : ubica x y p) (v : ubica x w q) : y=w ↔ p=q := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=p),←not_lt,←not_lt,←not_lt,←not_lt,
    orden u v,orden v u]

theorem retrocede (u : ubica x z q) (a : lee L y z) : ubica x y (escala L*q) := by
  obtain ⟨t,K,J,b,c,rfl⟩ := u
  exact ⟨t,K,L++J,b,(concatena L J y t).mpr ⟨z,a,c⟩,by rw [junta,mul_div_assoc]⟩

theorem avanza (u : ubica x y p) (a : lee L y z) : ubica x z (p/escala L) := by
  obtain ⟨q,v⟩ := existe.mp (transitiva (existe.mpr ⟨_,u⟩) (lado a))
  have e := (igual u (retrocede v a)).mp rfl
  rwa [e,mul_div_cancel_left₀ _ (positiva _).ne']

end CodexBCoordenadaDeUnaUve
#print axioms CodexBCoordenadaDeUnaUve.existe
#print axioms CodexBCoordenadaDeUnaUve.raiz
#print axioms CodexBCoordenadaDeUnaUve.orden
#print axioms CodexBCoordenadaDeUnaUve.igual
#print axioms CodexBCoordenadaDeUnaUve.avanza
