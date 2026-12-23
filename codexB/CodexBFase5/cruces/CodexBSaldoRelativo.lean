import CodexBRepartoReloj
import CodexBFronteraClase

/- Codex B · Dos relojes libres hasta un punto común. Se puede elegir
   cualquier punto posterior, incluso en una clase que escapara. -/
namespace CodexBSaldoRelativo
open Hienas CodexBDensidadGao CodexBClaseComun IgualdadIdentitaria
open CodexBMediasReloj Finset
open scoped Classical
noncomputable section
variable {z c m r i j k l x a b : ℕ}

def Coherente (z c m : ℕ) :=
  ∀ k l, C^[k] z=C^[l] z → saldo c k z ≡ saldo c l z [MOD m]

def En (z c m r i x k l : ℕ) := C^[k] x=C^[l] z ∧
    i+saldo c k x ≡ r+saldo c l z [MOD m]

def Casilla (z c m r i x : ℕ) := ∃ k l, En z c m r i x k l
def lamina (z c m r i : ℕ) := indicador (Casilla z c m r i)

theorem avance (x k : ℕ) : camino k x=C^[k] x := CodexBClaseComun.mapa x k

theorem dentro (h : Casilla z c m r i x) : Clase z x := by
  obtain ⟨u,v,g,_⟩ := h
  exact ⟨u,v,by rw [avance,avance,g]⟩

theorem sigue (h : En z c m r i x k l) (a : ℕ) : En z c m r i x (k+a) (l+a) := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm k,Nat.add_comm l,Function.iterate_add_apply,Function.iterate_add_apply,h.1]
  rw [suma,suma,h.1,←add_assoc,←add_assoc]
  exact h.2.add_right _

theorem paso : Casilla z c m r i x ↔ Casilla z c m r (i+cobra c x) (C x) := by
  constructor
  · rintro ⟨u,v,s⟩
    obtain ⟨a,b⟩ := sigue s 1
    rw [Function.iterate_succ_apply] at a
    rw [uno,←add_assoc] at b
    exact ⟨u,v+1,a,b⟩
  rintro ⟨u,v,a,b⟩
  exact ⟨u+1,v,by rwa [Function.iterate_succ_apply],by rwa [uno,←add_assoc]⟩

theorem reloj (z c m r : ℕ) : Reloj c (lamina z c m r) := by
  constructor
  · intro i x
    unfold lamina indicador
    split <;> norm_num
  intro i x
  unfold lamina indicador
  exact if_congr paso rfl rfl

theorem desplaza (g : i≡j [MOD m]) :
    Casilla z c m r i x ↔ Casilla z c m r j x := by
  constructor
  · rintro ⟨u,v,e,t⟩
    exact ⟨u,v,e,(g.symm.add_right _).trans t⟩
  rintro ⟨u,v,e,t⟩
  exact ⟨u,v,e,(g.add_right _).trans t⟩

theorem periodo (z c m r : ℕ) : Periodo m (lamina z c m r) := by
  intro i
  funext x
  have q : i+m≡i [MOD m] := by simp [Nat.ModEq]
  unfold lamina indicador
  exact if_congr (desplaza q) rfl rfl

theorem comun (p : Coherente z c m) (h : En z c m r i x k l)
    (f : En z c m r j x k a) : i≡j [MOD m] := by
  apply Nat.ModEq.add_right_cancel' (saldo c k x)
  exact h.2.trans (((p l a (h.1.symm.trans f.1)).add_left r).trans f.2.symm)

theorem unica (p : Coherente z c m) (h : Casilla z c m r i x)
    (f : Casilla z c m r j x) : i≡j [MOD m] := by
  obtain ⟨u,v,g⟩ := h
  obtain ⟨d,e,t⟩ := f
  have s := sigue t u
  rw [Nat.add_comm d] at s
  exact comun p (sigue g d) s

theorem diferencia (v : 0<m) (a b : ℕ) : ∃ i<m, i+b≡a [MOD m] := by
  let t := a+(m-1)*b
  refine ⟨t%m,Nat.mod_lt _ v,((Nat.mod_modEq t m).add_right b).trans ?_⟩
  have h : t+b=a+m*b := by
    unfold t
    rw [add_assoc,←Nat.succ_mul,show (m-1).succ=m by omega]
  rw [h]
  simp [Nat.ModEq]

theorem existe (v : 0<m) (h : Clase z x) (r c : ℕ) : ∃ i<m, Casilla z c m r i x := by
  obtain ⟨u,d,e⟩ := h
  obtain ⟨i,l,q⟩ := diferencia v (r+saldo c d z) (saldo c u x)
  rw [avance,avance] at e
  exact ⟨i,l,u,d,e,q⟩

theorem particion (p : Coherente z c m) (v : 0<m) (r x : ℕ) :
    ∑ i ∈ range m, lamina z c m r i x=indicador (Clase z) x := by
  by_cases h : Clase z x
  · obtain ⟨i,k,d⟩ := existe v h r c
    rw [sum_eq_single_of_mem i (mem_range.mpr k)]
    · simp [indicador,lamina,d,h]
    intro j u t
    have l : ¬Casilla z c m r j x :=
      fun g=>t ((unica p g d).eq_of_lt_of_lt (mem_range.mp u) k)
    simp [lamina,indicador,l]
  have q (i : ℕ) : ¬Casilla z c m r i x := mt dentro h
  simp [lamina,indicador,h,q]

end
end CodexBSaldoRelativo
#print axioms CodexBSaldoRelativo.paso
#print axioms CodexBSaldoRelativo.reloj
#print axioms CodexBSaldoRelativo.unica
#print axioms CodexBSaldoRelativo.particion
