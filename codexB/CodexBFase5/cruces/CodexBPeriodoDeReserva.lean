import CodexBLectorDeReserva

/- Codex B · En un padre son suficientes 44 bits y 13 tritos
   del índice para decidir si se conserva la fecha 45. -/
namespace CodexBPeriodoDeReserva
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBCortesCriticos (critico criterio)
open CodexBClasesCriticas (clases pertenece tritos)
open CodexBMayorPorPunto (B forma)
open CodexBTarjetas45 (Ficha finales)
open CodexBLectorDeReserva (menor)
open CodexBPermisosLocales (repetible)
open CodexBReservaMinima (reserva)
open CodexBArranque (Padre P)

def D := 2^44*3^13
def K := 2^16*3^13
def Periodo (d : ℕ) := ∀ r, Padre r → ∀ t, reserva (P r t) ↔ reserva (P r (t+d))

theorem pesos : finales.all (fun a=>decide (16≤a.h))=true := by decide +kernel

attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes clases finales
variable {v w z y n r : ℕ} {a : Ficha}

theorem pasa (e : z ≡ y [MOD 3^29]) (p : pertenece z) : pertenece y := by
  obtain ⟨b,s,g⟩ := p
  have f := List.all_eq_true.mp tritos _ s
  rw [Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨b,s,(show y%3^b.2=z%3^b.2 from e.symm.of_dvd (pow_dvd_pow 3 f.1.2.1)).trans g⟩

theorem corte (e : z ≡ y [MOD 2^16*3^29]) (p : critico z) : critico y := by
  rw [criterio] at p ⊢
  have g : z%589824=y%589824 := e.of_dvd (by decide)
  exact ⟨pasa (e.of_dvd (dvd_mul_left _ _)) p.1,by rw [viajero,←g];exact p.2⟩

theorem punto (f : a∈finales) (e : w ≡ n [MOD K]) :
    iterar 44 (a.w w) ≡ iterar 44 (a.w n) [MOD 2^16*3^29] := by
  rw [(forma f _).2,(forma f _).2]
  have d := of_decide_eq_true (List.all_eq_true.mp pesos _ f)
  have v : 2^16*3^29∣3^a.h*K := by
    rw [K,mul_left_comm,←pow_add]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by omega))
  exact ((e.mul_left' (3^a.h)).of_dvd v).add_left _

theorem trata (e : v ≡ w [MOD 589824*D]) (p : reserva v) : reserva w := by
  obtain ⟨⟨a,f,n,rfl⟩,h⟩ := p
  rw [show 589824*D=B*K by rfl] at e
  have s : w%B=a.w 0 := by
    have u : w%B=a.w n%B := e.symm.of_dvd (dvd_mul_right _ _)
    rwa [(forma f n).1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (menor f)] at u
  let m := w/B
  have g : w=a.w m := by rw [(forma f m).1,←s];exact (Nat.mod_add_div _ _).symm
  rw [g,(forma f n).1,(forma f m).1] at e
  have l : n ≡ m [MOD K] := Nat.ModEq.mul_left_cancel' (by decide : B≠0)
    (e.add_left_cancel' _)
  exact ⟨⟨a,f,m,g⟩,by rw [g];exact corte (punto f l) h⟩

theorem estable (e : v ≡ w [MOD 589824*D]) : reserva v ↔ reserva w :=
  ⟨trata e,trata e.symm⟩

theorem localiza : repetible reserva :=
  ⟨589824*D,by decide,fun _ _ _ _ e=>estable e⟩

theorem periodo : Periodo D := by
  intro r _ t
  apply estable
  rw [P,P,mul_add,←add_assoc]
  exact (Nat.add_mod_right _ _).symm

end CodexBPeriodoDeReserva
#print axioms CodexBPeriodoDeReserva.corte
#print axioms CodexBPeriodoDeReserva.estable
#print axioms CodexBPeriodoDeReserva.localiza
#print axioms CodexBPeriodoDeReserva.periodo
