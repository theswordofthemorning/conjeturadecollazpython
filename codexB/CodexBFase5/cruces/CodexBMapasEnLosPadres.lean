import CodexBTriangulacionDeTodasLasRamas

/- Codex B · R290. Versión desde la entrada D de cada padre.
   Un solo centro puede representar toda una parte visible. -/
namespace CodexBMapasEnLosPadres
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun dos)
open CodexBTriangulacionDeTodasLasRamas (Ve clase crece mapa)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w n k : ℕ}
set_option maxHeartbeats 1250000

def Contacto (x y k : ℕ) := Ve (iterar 2 x) (iterar 2 y) k

theorem alto (p : viajero x) (l : x<2^w) : iterar 2 x<2^(w+2) := by
  have := (dos p).1
  rw [pow_add]
  omega

theorem misma (x y : ℕ) : Identicos (iterar 2 x) (iterar 2 y) ↔ Identicos x y := by
  have a := QuinceMenos.adelante 2 x
  have b := QuinceMenos.adelante 2 y
  exact ⟨fun g=>identicos_trans a (identicos_trans g (identicos_symm b)),
    fun g=>identicos_trans (identicos_symm a) (identicos_trans g b)⟩

theorem seguro (p : viajero x) (q : viajero y) (l : x<2^w) (r : y<2^w)
    (b : 37*(w+2)≤k) (v : Contacto x y k) : Identicos x y :=
  (misma x y).mp (clase (comun p).1 (comun q).1 (alto p l) (alto q r) b v)

theorem conserva (p : viajero x) (q : viajero y) (l : x<2^w) (r : y<2^w)
    (b : 37*(w+2)≤k) (v : Contacto x y k) (u : k≤n) : Contacto x y n :=
  crece (comun p).1 (comun q).1 (alto p l) (alto q r) b v u

theorem completo (w : ℕ) : ∃ n, 37*(w+2)≤n ∧ ∀ k≥n, ∀ x<2^w, ∀ y<2^w,
    viajero x → viajero y → (Contacto x y k ↔ Identicos x y) := by
  obtain ⟨n,t,h⟩ := mapa (w+2)
  exact ⟨n,t,fun k u x l y r p q=>(h _ u _ (alto p l) _ (alto q r)
    (comun p).1 (comun q).1).trans (misma x y)⟩

theorem testigo (p : viajero x) (q : viajero y) (l : x<2^w) (r : y<2^w) :
    ¬Identicos x y ↔ ∀ k, 37*(w+2)≤k → ¬Contacto x y k := by
  refine ⟨fun g _ t a=>g (seguro p q l r t a),?_⟩
  intro g v
  obtain ⟨n,t,h⟩ := completo w
  exact g n t ((h n le_rfl x l y r p q).mpr v)

end CodexBMapasEnLosPadres
#print axioms CodexBMapasEnLosPadres.alto
#print axioms CodexBMapasEnLosPadres.misma
#print axioms CodexBMapasEnLosPadres.seguro
#print axioms CodexBMapasEnLosPadres.conserva
#print axioms CodexBMapasEnLosPadres.completo
#print axioms CodexBMapasEnLosPadres.testigo

