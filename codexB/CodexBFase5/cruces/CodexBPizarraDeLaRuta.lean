import CodexBDosVueltasBastan

/- Codex B · Probar sólo el primer miembro de un dibujo. Una
   bajada en la unión de este miembro se transfiere a todos.
   Las realizaciones pueden tener orígenes y destinos muy distintos. -/
namespace CodexBPizarraDeLaRuta
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo total relojes)
open CodexBConstanteDeLaVuelta (B valor traslada)
open CodexBCongruenciaDeTramos (espejo junta)
open CodexBDosRestosYUnaRuta (menor entrada primero)
open CodexBBajarUnaUve (positiva)
open CodexBResiduoDeLaUve (eleva M)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x d n : ℕ}
set_option maxHeartbeats 1500000

def Baja (w d : ℕ) := punta (sigue^[d] (menor w d))<punta (menor w d)
def NoSube (w d : ℕ) := punta (sigue^[d] (menor w d))≤punta (menor w d)

theorem extrema (p : viajero w) (q : viajero x) (h : Trazo w x d) :
    ∃ i, punta x=punta (menor w d)+M*2^reloj w d*i ∧
      punta (sigue^[d] x)=punta (sigue^[d] (menor w d))+M*3^total w d*i := by
  obtain ⟨r,t⟩ := primero p d
  obtain ⟨i,a,_⟩ := (CodexBDosRestosYUnaRuta.completo (d:=d) p).mp ⟨q,h,rfl⟩
  have b : x=eleva (menor w d) (2^reloj (menor w d) d*i) := by
    rw [a,(CodexBDosRestosYUnaRuta.escalas p r t).1,entrada,eleva,mul_assoc]
  refine ⟨i,?_⟩
  rw [b,(CodexBTramosDeUves.realiza r d i).2,(CodexBResiduoDeLaUve.salida r _).1,
    (CodexBResiduoDeLaUve.salida (CodexBRedFuncional.mantiene r d).1 _).1,
    (relojes p r t).1,(relojes p r t).2,mul_assoc M,mul_assoc M]
  exact ⟨rfl,rfl⟩

theorem pendiente (p : viajero w) (h : NoSube w d) :
    3^total w d≤2^reloj w d := by
  obtain ⟨q,t⟩ := primero p d
  apply Nat.le_of_mul_le_mul_right _ (positiva q)
  exact le_trans (Nat.le_add_right _ (B w d))
    (by rw [←traslada p q t];exact Nat.mul_le_mul_left _ h)

theorem monotona (p : viajero w) :
    NoSube w d ↔ ∀ x, viajero x → Trazo w x d → punta (sigue^[d] x)≤punta x := by
  constructor
  · intro h x q t
    obtain ⟨i,a,b⟩ := extrema p q t
    rw [a,b]
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pendiente p h)))
  exact fun h=>h _ (primero p d).1 (primero p d).2

theorem tachar (p : viajero w) :
    Baja w d ↔ ∀ x, viajero x → Trazo w x d → punta (sigue^[d] x)<punta x := by
  constructor
  · intro h x q t
    obtain ⟨i,a,b⟩ := extrema p q t
    rw [a,b]
    exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (pendiente p (le_of_lt h))))
  exact fun h=>h _ (primero p d).1 (primero p d).2

theorem completa (p : viajero w) (l : 0<d) (h : NoSube w d) :
    punta (sigue^[d] w)<punta w ∨ (menor w d=w ∧ sigue^[d] w=w) := by
  have t := (monotona p).mp h w p (fun _ _=>rfl)
  rcases lt_or_eq_of_le t with e|e
  · exact .inl e
  have g := CodexBResiduoDeLaUve.inyectiva (CodexBRedFuncional.mantiene p d).1 p e
  have a := (CodexBConstanteDeLaVuelta.necesaria p p l (fun _ _=>rfl) g).1
  obtain ⟨i,b,c⟩ := extrema p p (show Trazo w w d from fun _ _=>rfl)
  have z : i=0 := by
    by_contra! u
    have f := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left a (show 0<M by unfold M;positivity)) (Nat.pos_of_ne_zero u)
    unfold NoSube at h
    omega
  rw [z,mul_zero,add_zero] at b
  exact .inr ⟨CodexBResiduoDeLaUve.inyectiva (primero p d).1 p b.symm,g⟩

end CodexBPizarraDeLaRuta
#print axioms CodexBPizarraDeLaRuta.extrema
#print axioms CodexBPizarraDeLaRuta.pendiente
#print axioms CodexBPizarraDeLaRuta.monotona
#print axioms CodexBPizarraDeLaRuta.tachar
#print axioms CodexBPizarraDeLaRuta.completa
