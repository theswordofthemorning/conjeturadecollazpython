import CodexBTriadas45
import CodexBEntradaTemprana
import CodexBCorteDeLaRed

/- Codex B · Caracterización completa de los cortes que pueden
   aparecer en los positivos no múltiplos de tres con plazo 44.
   La fecha cero exige retirar los propios viajeros. -/
namespace CodexBCortesCriticos
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBClasesCriticas (clases pertenece tritos excluidas)
open CodexBArbolDeClases (entre completo)
open CodexBCorteDeLaRed (libre)
open CodexBTarjetas45 (finales fichas viaja cubre fin antes)
attribute [local irreducible] T iterar QuinceMenos.pendientes clases fichas finales

def critico (z : ℕ) := z%3≠0 ∧ libre 44 z

variable {x y z w i : ℕ}

theorem datos (p : pertenece z) : z%9=7 ∧ 513801205≤z := by
  have m : clases.all (fun a=>decide (513801205≤a.1))=true := by
    unfold clases
    decide +kernel
  obtain ⟨u,h,t⟩ := p
  have c := List.all_eq_true.mp tritos u h
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  constructor
  · rw [←Nat.mod_mod_of_dvd z (show 9∣3^u.2 from pow_dvd_pow 3
      (show 2≤u.2 by have := c.1.1;omega)),t,c.2]
  exact (of_decide_eq_true (List.all_eq_true.mp m u h)).trans (t ▸ Nat.mod_le z (3^u.2))

theorem excluye (p : pertenece z) : ¬entre z := by
  obtain ⟨a,g,e⟩ := p
  rintro ⟨u,b,i,l,rfl⟩
  have m : a.1<3^a.2 := e ▸ Nat.mod_lt _ (by positivity)
  exact CodexBInversionTernaria.ninguno b l (e.trans (Nat.mod_eq_of_lt m).symm)
    (List.all_eq_true.mp excluidas _ g)

theorem entre_fechas (h : z%3≠0) : ¬entre z ↔ pertenece z := by
  constructor
  · exact fun n=>(completo CodexBTriadas45.bien h).resolve_left n
  exact excluye

theorem positiva (c : pertenece z) (p : viajero w) (a : 0 < i)
    (f : iterar i w=z) : 44 ≤ i := by
  by_contra! l
  rcases le_or_gt i 16 with b|b
  · exact CodexBEntradaTemprana.temprano p a b (f.symm ▸ c)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.le
  exact excluye c ⟨w,p,j,by omega,f⟩

theorem criterio : critico z ↔ pertenece z ∧ ¬viajero z := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨(entre_fechas h).mp ?_,?_⟩
    · rintro ⟨w,p,i,l,f⟩
      have : 44 ≤ 16+i := g w p _ f
      omega
    intro p
    have : 44≤0 := g z p 0 (by rw [iterar])
    omega
  rintro ⟨a,b⟩
  refine ⟨by have := (datos a).1;omega,?_⟩
  intro w p i f
  by_cases u : i=0
  · rw [u,iterar] at f
    exact (b (f ▸ p)).elim
  exact positiva a p (by omega) f

theorem origen (c : critico z) :
    ∃ a∈finales, ∃ n, iterar 44 (a.w n)=z := by
  rcases CodexBBastanDieciocho.alcanzado c.1 with ⟨w,p,i,l,f⟩|⟨a,p,e⟩
  · have : 44≤16+i := c.2 w p.1 _ f
    omega
  have g := cubre p e
  have m : 44≤16+a.d := c.2 _ (viaja p _) _ g
  rw [fichas,List.mem_append] at p
  rcases p with q|q
  · exact ⟨a,q,_,by rwa [fin q] at g⟩
  have := antes q
  omega

end CodexBCortesCriticos
#print axioms CodexBCortesCriticos.datos
#print axioms CodexBCortesCriticos.entre_fechas
#print axioms CodexBCortesCriticos.positiva
#print axioms CodexBCortesCriticos.criterio
#print axioms CodexBCortesCriticos.origen
