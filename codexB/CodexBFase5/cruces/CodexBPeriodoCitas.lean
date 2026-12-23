import CodexBTritoCitas

/- Codex B · Periodo mínimo tanto de la tabla de precio como
   de la cola de la tabla física. Dos casillas lo imponen. -/
namespace CodexBPeriodoCitas
open Finset CodexBCuentaCitas CodexBBitCitas CodexBTritoCitas
variable {D i d M x : ℕ}

def Cola (D M : ℕ) := ∃ N, ∀ x, N≤x → ∀ i≤D, ∀ d≤D,
    #(despues x i d)=#(despues (x+M) i d)

theorem esquinas (D M : ℕ) :
    Repite (ultima D) M ∧ Repite (primera D) M ↔ 6^D∣M := by
  rw [CodexBBitCitas.minimo,CodexBTritoCitas.minimo,show (6:ℕ)=2*3 by decide,mul_pow]
  exact ⟨fun ⟨u,v⟩=>(Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd u v,
    fun t=>⟨dvd_of_mul_right_dvd t,dvd_of_mul_left_dvd t⟩⟩

theorem precio (D M : ℕ) : Periodo D M ↔ 6^D∣M := by
  refine ⟨fun h=>(esquinas D M).mp ⟨?_,?_⟩,fun ⟨n,t⟩=>t.symm ▸ seis D n⟩
  · exact fun _ a=>h _ a _ le_rfl 0 (Nat.zero_le _)
  exact fun _ a=>h _ a 0 (Nat.zero_le _) _ le_rfl

theorem traslado (a : 0<M) (D : ℕ) : Traduce D M ↔ 6^D∣M := by
  refine ⟨fun h=>(precio D M).mp (periodo h),?_⟩
  rintro ⟨n,rfl⟩
  exact multiple (Nat.pos_of_ne_zero (fun e=>by rw [e,mul_zero] at a;omega))

theorem coinciden (a : 6^D<x) (l : i≤D) (h : d≤D) :
    #(antes x i d)=#(despues x i d) := by
  have p : 0<x-6^D := by omega
  have v := (seis D 1 _ p i l d h).symm.trans (cuenta p l h (by decide : 0<1))
  rwa [mul_one,Nat.sub_add_cancel a.le] at v

theorem fisica (D M : ℕ) : Cola D M ↔ 6^D∣M := by
  rw [←precio]
  constructor
  · rintro ⟨N,v⟩ x a i l d h
    have p : 0<N+1 := by omega
    have r := Nat.le_mul_of_pos_left (N+1) (by positivity : 0<6^D)
    have g := v (x+6^D*(N+1)) (by omega) i l d h
    rw [add_right_comm x] at g
    exact (cuenta a l h p).trans (g.trans (cuenta (x:=x+M) (by omega) l h p).symm)
  intro v
  refine ⟨6^D+1,fun x a i l d h=>?_⟩
  exact (coinciden (by omega : 6^D<x) l h).symm.trans
    ((v x (Nat.lt_of_le_of_lt (Nat.zero_le _) a) i l d h).trans (coinciden (D:=D) (by omega) l h))

end CodexBPeriodoCitas
#print axioms CodexBPeriodoCitas.esquinas
#print axioms CodexBPeriodoCitas.precio
#print axioms CodexBPeriodoCitas.traslado
#print axioms CodexBPeriodoCitas.coinciden
#print axioms CodexBPeriodoCitas.fisica

