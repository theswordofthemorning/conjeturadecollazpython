import CodexBPasoPermitido
import CodexBCertificadoDeCorte
import CodexBRedesEn31483

/- Codex B · Todos los viajeros pasan el control hasta la fecha
   16 incluida. Las cinco puertas permiten continuar hasta 28. -/
namespace CodexBCubreHastaVeintiocho
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBTablaDeCortes CodexBEnsayoDeCorte CodexBPasoPermitido
open CodexBCertificadoDeCorte
open CodexBEncuentroDieciseis (viajero en)
attribute [local irreducible] T iterar peso marca QuinceMenos.pendientes
variable {x y r s i n d q : ℕ}

theorem primer_tramo (p : viajero x) (l : i≤16) : permite (iterar i x) := by
  obtain ⟨_,a,u,_⟩ := CodexBArranque.rasgo (CodexBPadresAltos.todas p)
  have g : alto 16 x 9 9 := by
    intro j t h
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    rw [CodexBNudoDeV.origen (en p),CodexBArranque.traslada _ h]
    exact u j t h
  have c : prefijo 16 (x%9) 9 9=true := by
    rw [Nat.mod_mod_of_dvd x (by decide : 9∣589824)] at a
    rcases a with a|a|a|a|a <;> rw [a]
    · exact clase0
    · exact clase1
    · exact clase3
    · exact clase6
    exact clase7
  have e := avance (n:=x/9) (by rw [Nat.mod_add_div];exact g) c l
  rwa [Nat.mod_add_div] at e

theorem sufijo (p : puerta q=true) (t : 0 < i) (l : i≤12) (n : ℕ) :
    permite (iterar i (q+4096*n)) := by
  have c := List.all_eq_true.mp p i (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have f := c.resolve_left t.ne'
  simp only [tramo] at f
  by_cases a : i<12
  · rw [ite_eq_left a] at f
    have m : 4096=2^i*2^(11-i)*2 := by
      rw [←pow_add,Nat.add_sub_of_le (by omega : i≤11)]
      rfl
    rw [m,mul_assoc (2^i*_),mul_assoc,(alzar _ _ _).1,
      show 3^peso i q*(2^(11-i)*(2*n))=2*3^peso i q*(2^(11-i)*n) by ring]
    exact todos f _
  rw [ite_eq_right a] at f
  have e : i=12 := by omega
  rw [e] at f ⊢
  rw [show 4096=2^12 by rfl,(alzar _ _ _).1]
  exact Or.inr (marca_todos f n)

theorem las_cinco (s : ℕ) : puerta (CodexBCincoPuertas.puerta s)=true := by
  obtain ⟨a,b,c,d,e⟩ := cinco
  rw [CodexBCincoPuertas.puerta]
  split_ifs <;> assumption

theorem largo (p : CodexBNudoCorto.Nudo r s x y) (l : i≤28) :
    permite (iterar i x) := by
  have a : viajero x := by unfold viajero;rw [p.1.2];exact p.1.1
  rcases le_or_gt i 16 with u|u
  · exact primer_tramo a u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u.le
  obtain ⟨k,f⟩ := p.2.2.1
  rw [sumar,f]
  exact sufijo (las_cinco _) (by omega) (by omega) k

end CodexBCubreHastaVeintiocho
#print axioms CodexBCubreHastaVeintiocho.primer_tramo
#print axioms CodexBCubreHastaVeintiocho.sufijo
#print axioms CodexBCubreHastaVeintiocho.largo
