import CodexBDesfasesAcotados
import CodexBFaseRaiz

/- Codex B · Empate cuando cada división dura una unidad y cada paso
   impar de C dura c. Para c=0 es el mismo tiempo de T y para c=1,
   el mismo tiempo de C. Se permiten pasos posteriores al 1. -/
namespace CodexBEncuentroReloj
open Hienas CodexBDensidadGao Salidas Reinicios CodexBSincronia
open CodexBSaldoRelativo CodexBMediaComun
variable {k l z x y m c : ℕ}

def Empata (z c x : ℕ) :=
  ∃ k l, C^[k] x=C^[l] z ∧ saldo c k x=saldo c l z

theorem cae (h : Empata z c x) (m : ℕ) : Casilla z c m 0 0 x := by
  obtain ⟨a,b,f,e⟩ := h
  exact ⟨a,b,f,by rw [e]⟩

theorem solo_fecha (z x : ℕ) :
    Empata z 1 x ↔ ∃ k, C^[k] x=C^[k] z := by
  have e (i n : ℕ) : saldo 1 i n=i := by rw [saldo,one_mul,suma_cuentas]
  constructor
  · rintro ⟨a,b,f,g⟩
    rw [e,e] at g
    exact ⟨a,by rwa [←g] at f⟩
  rintro ⟨i,t⟩
  exact ⟨i,i,t,by rw [e,e]⟩

theorem pasa (x k : ℕ) :
    iterar (saldo 0 k x+1) x=T (C^[k] x) := by
  induction k with
  | zero => rw [cero];rfl
  | succ k ih =>
    rw [suma,Function.iterate_succ_apply',
      show ∀ n, saldo 0 1 n=cobra 0 n by
        intro n;rw [uno,cero,add_zero]]
    by_cases p : C^[k] x%2=0
    · rw [cobra,ite_eq_left p,CodexBVisita.paso,ih,C_par p]
      congr 1
      exact ite_eq_left p
    rw [cobra,ite_eq_right p,add_zero,ih,C_impar (by omega)]
    unfold T
    split_ifs <;> omega

theorem solo_divisiones (z x : ℕ) : Empata z 0 x ↔ Coinciden x z := by
  constructor
  · rintro ⟨a,b,f,e⟩
    exact ⟨saldo 0 a x+1,by rw [pasa,e,pasa,f]⟩
  rintro ⟨d,h⟩
  refine ⟨d+peso d x,d+peso d z,?_,?_⟩
  · rw [CodexBSaldoAtajo.mapa,CodexBSaldoAtajo.mapa,h]
  rw [CodexBSaldoAtajo.cuenta,CodexBSaldoAtajo.cuenta,zero_mul,zero_mul]

theorem positivos (x d : ℕ) (h : mitades d x=0) :
    d=0 ∨ x<C^[d] x := by
  induction d generalizing x with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rw [mitades] at h
    have p : x%2=1 := by split at h <;> omega
    have l : x<C x := by rw [C_impar p];omega
    rw [Function.iterate_succ_apply]
    rcases ih (C x) (by omega) with rfl|s
    · exact Or.inr l
    exact Or.inr (l.trans s)

theorem fuga (v : 0<z) (p : Function.Injective (fun n=>C^[n] z)) (c : ℕ) :
    Comun (Empata z c) 0 := by
  apply CodexBDensidadCero.casillas v
  intro b
  refine ⟨c,b+1,0,0,by omega,?_,fun _ g=>cae g _⟩
  intro k l e
  rw [p e]

end CodexBEncuentroReloj
#print axioms CodexBEncuentroReloj.solo_fecha
#print axioms CodexBEncuentroReloj.solo_divisiones
#print axioms CodexBEncuentroReloj.fuga
