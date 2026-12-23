import CodexBTrasladoDeLaVisita

/- Codex B · Una regla afín para cada parte de los padres
   especificada por el corte. Identidad válida desde el índice cero. -/
namespace CodexBTablaDeUnaSalida
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida
open CodexBEntradaDeTodos (proyecta ganador edad)
open CodexBUnaSalida
open CodexBTrasladoDeLaVisita
open CodexBTrasladaCita (mueve factor)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x w n D : ℕ}
set_option maxHeartbeats 1000000

def modulo (D : ℕ) := 6^D*589824
noncomputable def coef (D w : ℕ) :=
  factor D (corte w) (cita w) (peso (corte w) w) (peso (cita w) (sigue w))

theorem fecha (h : corte w≤D) (n : ℕ) : corte (alza D w n)=corte w := by
  have e (i : ℕ) (l : i≤D) : i<corte (alza D w n) ↔ i<corte w := by
    rw [←dentro,←dentro,fiel l]
  have a := (e _ h).not.mpr (lt_irrefl _)
  have b : corte (alza D w n)≤D := (le_of_not_gt a).trans h
  exact le_antisymm (le_of_not_gt a) (le_of_not_gt ((e _ b).not.mp (lt_irrefl _)))

theorem copia (p : viajero w) (h : corte w≤D) (n : ℕ) :
    sigue (alza D w n)=cambia D w (corte w) (cita w) (sigue w) n ∧
    cita (alza D w n)=cita w := by
  have q := ((enlaza p).2.1).trans h
  have g := traslada (x:=w) h q (relevo p) n
  change proyecta (punta (alza D w n))=_ ∧ edad (punta (alza D w n))=_
  rw [punta,fecha h]
  exact ganador g

theorem tabla (p : viajero w) (h : corte w≤D) (n : ℕ) :
    viajero (w+modulo D*n) ∧ corte (w+modulo D*n)=corte w ∧
    cita (w+modulo D*n)=cita w ∧
    sigue (w+modulo D*n)=sigue w+coef D w*(589824*n) := by
  rw [show w+modulo D*n=alza D w n by rw [modulo,alza,mul_assoc]]
  exact ⟨(mismo _ _ _).mpr p,fecha h n,(copia p h n).2,(copia p h n).1⟩

theorem universal (p : viajero x) :
    ∃ w<modulo 45, viajero w ∧ ∃ n, x=w+modulo 45*n ∧
      corte x=corte w ∧ cita x=cita w ∧ sigue x=sigue w+coef 45 w*(589824*n) := by
  let w := x%modulo 45
  let n := x/modulo 45
  have e : x=w+modulo 45*n := (Nat.mod_add_div _ _).symm
  have q : viajero w := by
    rw [e,modulo,mul_assoc] at p
    exact (mismo _ _ _).mp p
  refine ⟨w,Nat.mod_lt _ (by unfold modulo;positivity),q,n,e,?_⟩
  rw [e]
  exact (tabla q (plazo w) n).2

theorem localiza (p : viajero x) :
    ∃ w<modulo (corte x), viajero w ∧ corte w=corte x ∧
      ∃ n, x=w+modulo (corte x)*n ∧ cita x=cita w ∧
        sigue x=sigue w+coef (corte x) w*(589824*n) := by
  let D := corte x
  let w := x%modulo D
  let n := x/modulo D
  have e : x=w+modulo D*n := (Nat.mod_add_div _ _).symm
  have f : x=alza D w n := e.trans (by rw [modulo,alza,mul_assoc])
  have q : viajero w := (mismo _ _ _).mp (show viajero (alza D w n) by rwa [←f])
  have h : corte w≤D := by
    by_contra! t
    have z := (fiel (x:=w) (le_refl D) n).mpr (dentro.mpr t)
    rw [←f] at z
    exact sale x z
  have u : corte x=corte w := (congrArg corte f).trans (fecha h n)
  refine ⟨w,Nat.mod_lt _ (by unfold modulo;positivity),q,u.symm,n,e,?_,?_⟩
  · exact (congrArg cita e).trans (tabla q h n).2.2.1
  exact (congrArg sigue e).trans (tabla q h n).2.2.2

end CodexBTablaDeUnaSalida
#print axioms CodexBTablaDeUnaSalida.fecha
#print axioms CodexBTablaDeUnaSalida.copia
#print axioms CodexBTablaDeUnaSalida.tabla
#print axioms CodexBTablaDeUnaSalida.universal
#print axioms CodexBTablaDeUnaSalida.localiza
