import CodexBPocasV

/- Codex B · Dos potencias próximas por un argumento entero de
   casillas. No se necesita un resultado de aproximación externo. -/
namespace CodexBDosPotencias
open Finset
variable {L i j a b X Y U V : ℕ}

def nivel (i : ℕ) := Nat.log 2 (3^i)
def caja (L i : ℕ) := L*3^i/2^nivel i

theorem banda (l : 0<L) (i : ℕ) : L≤caja L i ∧ caja L i<2*L := by
  have a : 2^nivel i≤3^i := Nat.pow_log_le_self _ (by positivity)
  have t : 3^i<2^(nivel i+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at t
  unfold caja
  constructor
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left _ a)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact (Nat.mul_lt_mul_of_pos_left t l).trans_le (by rw [mul_left_comm,mul_assoc])

theorem misma (u : 0<L) :
    ∃ i j, i<j ∧ j≤L ∧ caja L i=caja L j := by
  have h : #(Ico L (2*L)) < #(range (L+1)) := by rw [Nat.card_Ico,card_range];omega
  obtain ⟨i,m,j,n,t,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=caja L) h
    (fun x _=>mem_Ico.mpr (banda u x))
  rw [mem_range] at m n
  rcases lt_or_gt_of_ne t with v|v
  · exact ⟨i,j,v,by omega,e⟩
  exact ⟨j,i,v,by omega,e.symm⟩

theorem razon (a : 0<V) (p : 0<U) (w : V≤Y) (e : L*X/U=L*Y/V) :
    L*X*V<(L+1)*Y*U := by
  have d := Nat.lt_mul_div_succ (L*X) p
  rw [e] at d
  calc
      _ < U*(L*Y/V+1)*V := Nat.mul_lt_mul_of_pos_right d a
      _ = (L*Y/V*V+V)*U := by ring
      _ ≤ (L*Y+Y)*U := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) w)
      _ = _ := by rw [Nat.succ_mul]


theorem distinta (p : 0<a) (b : ℕ) : 3^a≠2^b := by
  cases b with
  | zero => exact (Nat.one_lt_pow p.ne' (by decide : 1<3)).ne'
  | succ b => exact (CodexBPodaRecord.distinto b a).symm

theorem cerca (h : 0<L) :
    ∃ a b, 0<a ∧ a≤L ∧
      L*3^a<(L+1)*2^b ∧ L*2^b<(L+1)*3^a ∧ 3^a≠2^b := by
  obtain ⟨i,j,u,v,e⟩ := misma h
  have w : nivel i≤nivel j := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) u.le)
  obtain ⟨a,s⟩ := Nat.exists_eq_add_of_le u.le
  obtain ⟨b,t⟩ := Nat.exists_eq_add_of_le w
  have r := razon (by positivity) (by positivity : 0<2^nivel j)
    (Nat.pow_log_le_self 2 (by positivity : 3^i≠0)) e.symm
  have q := razon (by positivity) (by positivity : 0<2^nivel i)
    (Nat.pow_log_le_self 2 (by positivity : 3^j≠0)) e
  change L*3^j*2^nivel i<(L+1)*3^i*2^nivel j at r
  change L*3^i*2^nivel j<(L+1)*3^j*2^nivel i at q
  rw [t,s,pow_add,pow_add] at r q
  refine ⟨a,b,by omega,by omega,?_,?_,distinta (by omega) b⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^i*2^nivel i)
    linarith only [r]
  apply Nat.lt_of_mul_lt_mul_left (a:=3^i*2^nivel i)
  linarith only [q]

end CodexBDosPotencias

#print axioms CodexBDosPotencias.misma
#print axioms CodexBDosPotencias.cerca
