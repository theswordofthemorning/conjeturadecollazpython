import CodexBUnaExcepcionTernaria
import CodexBSeisTablas

/- Codex B · El sufijo 303 lleva de cualquier padre de peso once
   a cualquier padre de resto cero conservando las dos reservas. -/
namespace CodexBReservaDeOnce
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro origen)
open CodexBEncuentroDieciseis (viajero minima limite)
open CodexBResiduoTrazo (modulo expresa)
open CodexBAccesoCita (ley orden)
open CodexBFormulaDeCita (tres)
open CodexBUnaExcepcionTernaria (todos revisa fila antigua prueba)
open CodexBPrevioDeV (previo)
open CodexBTextoDeUves (enlace)
open CodexBUltimoBrazo (V)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBElOtroBrazo (solo)
open CodexBSetentaYDos (vale)
open CodexBTresTritosDeReserva (guarda anterior dieciseis)
open CodexBCruceVeintisiete (por)
open CodexBUnResiduoPorSalida (indice)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y r s u j n p : ℕ}

def libre (x : ℕ) := ¬previo x ∧ minima x

theorem reserva (h : Cruce y x) (l : libre y) : guarda y := ⟨solo h l.1,l.2⟩
theorem facil (a : viajero x) (h : vale x=true) : libre x := ⟨anterior h,dieciseis a h⟩

theorem nueve (e : x=u+modulo j 2*3^p*n) (h : 7≤p) : x%19683=u%19683 := by
  have a : 19683∣3^2*3^p := by
    rw [←pow_add]
    exact pow_dvd_pow 3 (show 9≤2+p by omega)
  obtain ⟨d,g⟩ := a
  rw [e,modulo,mul_assoc (2^j),g,←mul_assoc,mul_comm (2^j) 19683,
    mul_assoc 19683,mul_assoc 19683,Nat.add_mul_mod_self_left]

theorem anterior16 (p : viajero x) (a : x%729=108) (b : x%19683≠16146) :
    minima x := by
  apply (CodexBDosVecinos.minimo p).mpr
  intro j l y q e
  obtain ⟨u,v⟩ := ley l p q rfl rfl e
  have f := limite p q (orden l p q e) l e
  have h := (expresa
    (Nat.mod_lt x (by unfold modulo;positivity) : x%modulo j 2<modulo j 2) rfl).1
  rw [h,(expresa (J:=16) (K:=2) (r:=y%589824) (Nat.mod_lt y (by decide)) (x:=y) rfl).1] at f
  have w := tres v (by omega)
  have g : revisa (y%589824)=true := List.all_eq_true.mp todos _ q
  have m := List.all_eq_true.mp g j (List.mem_range.mpr (by omega))
  rw [fila,u] at m
  simp only [decide_eq_true_eq] at m
  obtain ⟨t,z⟩ := m (Eq.trans (show _=x%729 from w.symm) a)
  exact b ((nueve v t).trans z)

theorem anterior39 (a : x%729=108) (b : x%19683≠16146) : ¬previo x := by
  rintro ⟨d,y,e⟩
  cases d with
  | una r s =>
    rw [enlace] at e
    have k := CodexBIntermedioNecesario.diez e.1 e.2.1 e.2.2
    have z := List.all_eq_true.mp antigua _ e.1.1
    simp only [prueba,Bool.and_eq_true,decide_eq_true_eq] at z
    obtain ⟨m,g⟩ := pow_dvd_pow 3 k
    have u := e.2.2
    rw [origen e.1,show P r (y/589824)=r+2^14*(36*(y/589824)) by unfold P;ring,
      (alzar _ _ _).1,g,V] at u
    rw [mul_assoc] at u
    generalize m*(36*(y/589824))=t at u
    have := z.2 k (by omega)
    omega
  | dos r s =>
    have f := CodexBRestosDeEntrada.largo e
    rw [V,CodexBRestosDeEntrada.veintiocho] at f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    omega

theorem once (h : por r s 303 y x) (l : peso 16 r=11) : libre x := by
  have f := List.all_eq_true.mp antigua _ h.1.1
  simp only [prueba,Bool.and_eq_true,decide_eq_true_eq] at f
  have z := f.1 l
  obtain ⟨m,e⟩ := h.2.2.1
  have t := h.2.2.2
  rw [show 27=16+11 by rfl,sumar,e,(alzar _ _ _).1,V] at t
  have a : iterar 11 303=325 ∧ peso 11 303=7 := by
    decide +kernel
  rw [a.1,a.2] at t
  rw [origen h.1,indice,l] at e
  have g : x%729=108 := by omega
  have b : x%19683≠16146 := by omega
  exact ⟨anterior39 g b,anterior16 (CodexBRedAmpliada.via h.2.1) g b⟩

end CodexBReservaDeOnce
#print axioms CodexBReservaDeOnce.anterior16
#print axioms CodexBReservaDeOnce.anterior39
#print axioms CodexBReservaDeOnce.once
