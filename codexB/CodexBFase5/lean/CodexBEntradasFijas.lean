import CodexBInicioTernario
import CodexBBordeV

/- Codex B · Muchas cimas pares incluso al prescribir los primeros
   tritos. Hay margen para aumentar el reloj y el peso por cantidades
   fijas, sin consumir la garantía sobre la cantidad de entradas. -/
namespace CodexBEntradasFijas
open Salidas Reinicios CodexBTroncoPar CodexBInicioTernario CodexBRamasPares
open CodexBIntervalosV CodexBRangoPrecio CodexBConstanteClase CodexBArbolCima
variable {x a h K L k d b j p q r s i : ℕ} {u v : ℝ}

def Lote (x a K k d h : ℕ) := ∃ S : Finset ℕ, 4^h≤S.card ∧
  ∀ z∈S, Entra x k d z ∧ ∃ t, z=a+3^K*t

theorem muchos (f : a%3=2) (p : 0<K) :
    ∃ B, ∀ x k d h, x%3≠0 → 2*h+2≤k → 4*k+2*h+B≤d → Lote x a K k d h := by
  obtain ⟨B,g,c⟩ := inicio f p
  refine ⟨B,?_⟩
  intro x k d h w m n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨S,j,t⟩ := con_inicio g c w (k:=k) (r:=h) (d:=d) (by omega)
  exact ⟨S,(sobran (by omega)).trans j,t⟩

theorem holgura (a : 0<x) (t : 0<p) (f : 0<q) (m : p*s<r*q)
    (w : Cubre x i r s) (L : ℕ) :
    ∃ A, 0<A ∧ ∀ b j h, Llega b j x → A*128^h≤b+1 →
      ∃ k d, 2*h+2≤k ∧ 4*k+2*h+L≤d ∧ 2^d*x<3^k*(b+1) ∧
        Entre p q r s (peso j x+k) (j+d) := by
  obtain ⟨A,g,v⟩ := ajusta a t f m w
  refine ⟨A*128^L,by positivity,?_⟩
  intro b j h e z
  rw [mul_assoc,←pow_add] at z
  obtain ⟨i,d,l,r,f⟩ := v _ _ _ e z
  exact ⟨_,d,by omega,by omega,r,f⟩

noncomputable def coste (i w : ℕ) : ℝ := (2^i:ℕ)/(3^w:ℕ)

theorem ubica (t : 0<q) (a : 0<s) (l : u<(p:ℝ)/q) (d : (r:ℝ)/s<v)
    (g : Entre p q r s k i) : u<coste i k ∧ coste i k<v := by
  refine ⟨l.trans ?_,lt_trans ?_ d⟩
  · rw [coste,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (q:ℝ)]
    exact_mod_cast g.1
  rw [coste,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (s:ℝ)]
  exact_mod_cast g.2

theorem elige (a : 0<x) (n : 0≤u) (m : u<v) (r' : v≤razon x i) (L : ℕ) :
    ∃ A, 0<A ∧ ∀ b j h, Llega b j x → A*128^h≤b+1 →
      ∃ k d, 2*h+2≤k ∧ 4*k+2*h+L≤d ∧ 2^d*x<3^k*(b+1) ∧
        u<coste (d+j) (k+peso j x) ∧ coste (d+j) (k+peso j x)<v := by
  obtain ⟨p,q,z,g,l,f⟩ := racional n m
  obtain ⟨r,s,_,t,c,e⟩ := racional (n.trans l.le) f
  have w : Cubre x i r s := by
    have y := e.trans_le r'
    rw [razon,div_lt_div_iff₀ (by positivity) (by positivity)] at y
    unfold Cubre
    rw [mul_assoc,mul_assoc,mul_comm s]
    exact_mod_cast y.le
  obtain ⟨A,i,v'⟩ := holgura a z g (entre g t c) w L
  refine ⟨A,i,?_⟩
  intro b j h p q
  obtain ⟨k,d,m,f,s,w⟩ := v' _ _ _ p q
  rw [add_comm _ k,add_comm j] at w
  exact ⟨k,d,m,f,s,ubica g t l e w⟩

end CodexBEntradasFijas

#print axioms CodexBEntradasFijas.muchos
#print axioms CodexBEntradasFijas.elige

