import CodexBCalendarioDeCimas

/- Codex B · R221. Si volvemos a ver un 11, ninguna de las
   tres fechas anteriores era cima. Cuatro fechas atrás se
   puede decidir la cima aun sin saber el quinto bit. -/
namespace CodexBTresFechasSinCima
open Salidas (T iterar sumar)
open Reinicios (alzar)
open CodexBAntesDeDosImpares (indice)
open CodexBVallesYAltos (Alto Sube)
open CodexBInicioDeUnaSubida (Entra)
open CodexBCalendarioDeCimas (Cima)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y i j n : ℕ}
set_option maxHeartbeats 1650000

def FinDeCorte (x : ℕ) := x%16=3 ∧ Entra (indice x)
def Penultima (x : ℕ) := x%32=3 ∨ x%32=11 ∨ x%32=19
instance (x : ℕ) : Decidable (FinDeCorte x) := by unfold FinDeCorte;infer_instance
instance (x : ℕ) : Decidable (Penultima x) := by unfold Penultima;infer_instance

theorem pasa (g : x≡y [MOD 2^i*n]) :
    iterar i x≡iterar i y [MOD n] := by
  wlog l : x≤y generalizing x y
  · exact (this g.symm (by omega)).symm
  obtain ⟨j,e⟩ := (Nat.modEq_iff_dvd' l).mp g
  have t : y=x+2^i*(n*j) := by rw [←mul_assoc];omega
  rw [t,(alzar ..).1,mul_left_comm (3^_) n]
  unfold Nat.ModEq;rw [Nat.add_mul_mod_self_left]

theorem cara (x : ℕ) : Cima x ↔ Penultima x ∧ Entra (indice x) := by
  rw [Cima,Alto,@and_comm (Entra _) _,←and_assoc]
  apply and_congr_left'
  have h : ∀ z : Fin 32, z.val%4=3 ∧ ¬Sube (indice z.val) ↔ Penultima z.val := by decide +kernel
  have q := h ⟨x%32,by omega⟩
  change x%32%4=3 ∧ ¬Sube (indice (x%32)) ↔ Penultima (x%32) at q
  have v : Sube (indice x) ↔ Sube (indice (x%32)) := by
    have e : indice x%8 = indice (x%32)%8 := by unfold indice;omega
    have f := (show indice x≡indice (x%32) [MOD 8] from e).of_dvd (by decide : 2∣8)
    rw [Sube,Sube,e,show indice x%2 = indice (x%32)%2 from f]
  rw [v]
  simpa only [Penultima,Nat.mod_mod_of_dvd _ (by decide : 4∣32),Nat.mod_mod] using q

theorem ultima (f : iterar 4 x%4=3) : Cima x ↔ FinDeCorte x := by
  have e : x%32≠11 := by
    intro h
    have t := (alzar 4 11 (x/16)).1
    have g : 11+2^4*(x/16)=x := by omega
    rw [g,show iterar 4 11=20 by decide +kernel,show Reinicios.peso 4 11=3 by decide +kernel] at t
    omega
  rw [cara]
  rw [FinDeCorte]
  apply and_congr_left'
  unfold Penultima
  omega

theorem tres (a : 0 < i) (b : i≤3) (p : iterar i x%4=3) : ¬Cima x := by
  intro g
  have t := (cara _).mp g
  have h : ∀ j : Fin 4, 0<j.val → ∀ z : Fin 32, Penultima z.val → iterar j.val z.val%4≠3 :=
    by decide +kernel
  have f : Penultima (x%32) := by simpa only [Penultima,Nat.mod_mod] using t.1
  have u := h ⟨i,by omega⟩ a ⟨x%32,by omega⟩ f
  have w : 2^i*4∣32 := by interval_cases i <;> decide
  have k := pasa ((show x%32≡x [MOD 32] from Nat.mod_modEq _ _).of_dvd w)
  exact u (Eq.trans (show iterar i (x%32)%4 = iterar i x%4 from k) p)

theorem en_uno (p : x%4=3) : Cima (T x) ↔ Penultima (T x) := by
  rw [cara]
  refine ⟨And.left,fun h=>⟨h,?_⟩⟩
  unfold Penultima at h
  have u : T x=(3*x+1)/2 := by rw [T,ite_eq_right (by omega)]
  unfold Entra indice
  omega

theorem paso_dos (p : x%4=3) :
    iterar 2 x≡iterar 2 (x%65536) [MOD 147456] := by
  have a := (alzar 2 (x%65536) (16384*(x/65536))).1
  have f : Reinicios.peso 2 (x%65536)=2 := by
    have b := (CodexBAntesDeDosImpares.pareja _).mp (by omega : x%65536%4=3)
    rw [Reinicios.peso,Reinicios.peso,Reinicios.peso,b.1,b.2]
  rw [show x%65536+2^2*(16384*(x/65536))=x by omega,f] at a
  unfold Nat.ModEq
  omega

end CodexBTresFechasSinCima
#print axioms CodexBTresFechasSinCima.pasa
#print axioms CodexBTresFechasSinCima.ultima
#print axioms CodexBTresFechasSinCima.tres
#print axioms CodexBTresFechasSinCima.en_uno
#print axioms CodexBTresFechasSinCima.paso_dos
