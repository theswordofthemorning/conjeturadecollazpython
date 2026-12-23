import CodexBSetentaYDos

/- Codex B · Con tres tritos en el índice se puede conservar al
   viajero en ambas redes anteriores e imponerle cualquier lista
   finita no vacía de cancelaciones nuevas. -/
namespace CodexBTresTritosDeReserva
open Salidas (iterar T)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero minima limite)
open CodexBRedDeOmar (Minima)
open CodexBSetentaYDos (vale revisa previa todos fila)
open CodexBResiduoTrazo (modulo expresa)
open CodexBAccesoCita (ley orden)
open CodexBFormulaDeCita (tres)
open CodexBAisladoDeLasUves (despejado sin_entrada aislado)
open CodexBUltimoBrazo (V)
open CodexBPrevioDeV (previo)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBArranque (P Padre)
open CodexBAjusteEnlace (rectangulo)
open CodexBCadenasDeVeintisiete (PadreW ultimo exacta)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {y x z r s b t : ℕ}

theorem dieciseis (p : viajero x) (a : vale x=true) : minima x := by
  apply (CodexBDosVecinos.minimo p).mpr
  intro j l y q e
  obtain ⟨u,v⟩ := ley l p q rfl rfl e
  have f := limite p q (orden l p q e) l e
  have h := (expresa
    (Nat.mod_lt x (by unfold modulo;positivity) : x%modulo j 2<modulo j 2) rfl).1
  rw [h,(expresa (J:=16) (K:=2) (r:=y%589824) (Nat.mod_lt y (by decide)) (x:=y) rfl).1] at f
  have w := (tres v (by omega)).of_dvd (by decide : 243∣729)
  have g : revisa (y%589824)=true := List.all_eq_true.mp todos _ q
  have m := List.all_eq_true.mp g j (List.mem_range.mpr (by omega))
  rw [fila,u] at m
  unfold vale at a
  rw [show x%243=_ from w] at a
  simp [vale,a] at m

theorem anterior (a : vale x=true) : ¬previo x := by
  have g := List.all_eq_true.mp previa (x%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have f : vale (x%243)=true := by unfold vale at *;rwa [Nat.mod_mod]
  rw [f,Bool.not_true,Bool.false_or] at g
  exact sin_entrada g (by decide) (show V (x%243) ≡ V x [MOD 729] by unfold V Nat.ModEq;omega)

def guarda (y : ℕ) := aislado y ∧ minima y

theorem reserva (p : Cruce y x) (q : vale y=true) : guarda y :=
  ⟨CodexBElOtroBrazo.solo p (anterior q),dieciseis p.mayor q⟩

def j (r : ℕ) := if r%9=1 then 5 else 0

theorem elige (p : Padre r) : ∃ b<27, ∀ t, t%27=b → vale (P r t)=true := by
  have h := (CodexBArranque.rasgo (CodexBPadresAltos.todas p)).2.1
  have v : vale (r%9+9*j r)=true := by
    unfold j
    rcases h with e|e|e|e|e <;> rw [e] <;> decide +kernel
  have u := (CodexBTachaPadres.padres.2 _ p).2
  obtain ⟨b,a,k,_,e⟩ := rectangulo (m:=65536) (n:=27) (a:=r/9) (b:=j r)
    (by decide) (by decide) (by decide) (by omega) (by unfold j;split <;> decide)
  refine ⟨b,a,fun t l=>?_⟩
  have w : P r t%243=(r%9+9*j r)%243 := by unfold P;omega
  rwa [vale,w]

theorem todas (r s : PadreW) (L : List PadreW) :
    ∃ i<2^(27*(L.length+1)+11)*27, ∃ j<3^(17*(L.length+1)+3)*2^11, ∀ n,
      let y := P r.val (i+2^(27*(L.length+1)+11)*27*n)
      let x := P (ultimo s L).val (j+3^(17*(L.length+1)+3)*2^11*n)
      guarda y ∧ exacta (s::L) y x := by
  obtain ⟨b,h,f⟩ := elige r.property
  obtain ⟨i,l,q,t,a,g⟩ := CodexBHastaLaUltimaV.cualquier_lista r (s::L) (m:=3) h
  refine ⟨i,l,t,a,fun n=>⟨?_,g n⟩⟩
  obtain ⟨z,_,p,_⟩ := (g n).1
  apply reserva p
  apply f
  rw [show (3:ℕ)^3=27 by decide,mul_comm _ 27,mul_assoc,Nat.add_mul_mod_self_left]
  exact q

end CodexBTresTritosDeReserva
#print axioms CodexBTresTritosDeReserva.dieciseis
#print axioms CodexBTresTritosDeReserva.anterior
#print axioms CodexBTresTritosDeReserva.elige
#print axioms CodexBTresTritosDeReserva.todas
