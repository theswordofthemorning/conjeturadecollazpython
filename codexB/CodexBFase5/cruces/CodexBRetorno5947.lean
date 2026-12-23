import CodexBSeparacion5947
import CodexBAlturaGarner

/- Codex B · Si hubiera una vuelta a un valor mayor que 4,
   la órbita completa estaría por encima del intervalo certificado.
   El margen lineal 3M-p evita una potencia de base grande. -/
namespace CodexBRetorno5947
open IgualdadIdentitaria Salidas
attribute [local irreducible] camino
variable {v x k p e d : ℕ}

theorem vuelve (h : camino k v=v) (j : ℕ) : camino (k*j) v=v := by
  induction j with
  | zero => rw [mul_zero,camino]
  | succ j ih => rw [Nat.mul_succ,camino_suma,ih,h]

theorem suelo (g : 4<v) (l : 0<k) (h : camino k v=v) (i : ℕ) :
    589824≤camino i v := by
  have p : 0<camino i v := by
    induction i with
    | zero => rw [camino];omega
    | succ i ih =>
      rw [camino_mas_uno]
      rcases Nat.mod_two_eq_zero_or_one (camino i v) with a|a
      · rw [paso_par a];omega
      rw [paso_impar a];omega
  by_contra! c
  obtain ⟨j,e⟩ := BasesPadres.intervalo _ p c
  obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left (i+j) l)
  have t := vuelve h (i+j)
  rw [r,camino_suma,camino_suma i j,e] at t
  have f := CodexBAlturaGarner.ciclo u
  omega

theorem impar (l : p+1≤5947) (a : 589824≤x) :
    (1769472-(p+1))*(3*x+1)≤(1769472-p)*(3*x) := by
  rw [show 1769472-p=1769472-(p+1)+1 by omega,mul_add,add_mul,one_mul,mul_one]
  omega

theorem cuenta (c : ∀ i, 589824≤camino i v) (l : k≤5947) :
    ∃ p e, p+e=k ∧ 3^p*v+p≤2^e*camino k v ∧
      (1769472-p)*(2^e*camino k v)≤1769472*(3^p*v) := by
  induction k with
  | zero => exact ⟨0,0,by simp [camino]⟩
  | succ k ih =>
    obtain ⟨p,e,t,a,b⟩ := ih (by omega)
    rw [camino_mas_uno]
    rcases Nat.mod_two_eq_zero_or_one (camino k v) with s|s
    · refine ⟨p,e+1,by omega,?_⟩
      rw [paso_par s,pow_succ,mul_assoc,show 2*(camino k v/2)=camino k v by omega]
      exact ⟨a,b⟩
    rw [paso_impar s]
    refine ⟨p+1,e,by omega,?_,?_⟩
    · have u := Nat.one_le_pow e 2 (by decide)
      rw [pow_succ',mul_assoc,mul_add,mul_left_comm (2^e),mul_one]
      omega
    calc
      _ = 2^e*((1769472-(p+1))*(3*camino k v+1)) := by ring
      _ ≤ 2^e*((1769472-p)*(3*camino k v)) :=
        Nat.mul_le_mul_left _ (impar (by omega) (c k))
      _ = 3*((1769472-p)*(2^e*camino k v)) := by ring
      _ ≤ 3*(1769472*(3^p*v)) := Nat.mul_le_mul_left _ b
      _ = _ := by rw [pow_succ];ring

theorem sin_retorno (g : 4<v) (l : 0<k) (s : k≤5947) : camino k v≠v := by
  intro h
  obtain ⟨p,e,t,a,b⟩ := cuenta (suelo g l h) s
  rw [h] at a b
  have u : 0<v := by omega
  have f : 0<p := by
    by_contra! q
    rw [show p=0 by omega,pow_zero,one_mul] at b
    have r := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<e by omega)
    have := Nat.mul_lt_mul_of_pos_right r u
    rw [pow_zero,one_mul] at this
    omega
  have j : 3^p<2^e := Nat.lt_of_mul_lt_mul_right (by omega : 3^p*v<2^e*v)
  have w := CodexBSeparacion5947.brecha f (t.le.trans s) j
  rw [←mul_assoc,←mul_assoc] at b
  exact (Nat.mul_lt_mul_of_pos_right w u).not_ge b

end CodexBRetorno5947
#print axioms CodexBRetorno5947.suelo
#print axioms CodexBRetorno5947.cuenta
#print axioms CodexBRetorno5947.sin_retorno
