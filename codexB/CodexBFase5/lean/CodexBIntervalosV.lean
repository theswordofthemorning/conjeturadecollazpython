import CodexBConstanteClase

/- Codex B · A cualquier altura de récord suficientemente grande,
   todo intervalo interior del espectro contiene un precio inverso
   común a muchas cimas pares. Los umbrales dependen del intervalo. -/
namespace CodexBIntervalosV
open Salidas Reinicios CodexBArbolCima CodexBPrimerExceso CodexBRangoPrecio
open CodexBConstanteClase CodexBBandasV
variable {p q r s x y i b h : ℕ} {u v : ℝ}

noncomputable def inverso (y i : ℕ) : ℝ :=
  (2^i:ℕ)/(3^peso i y:ℕ)

def Franja (b : ℕ) (u v : ℝ) (h : ℕ) := ∃ i w, ∃ S : Finset ℕ, 4^h≤S.card ∧
  ∀ y∈S, y%6=2 ∧ Llega b i y ∧ peso i y=w ∧ u< inverso y i ∧ inverso y i<v

theorem racional (a : 0≤u) (l : u<v) :
    ∃ p q : ℕ, 0<p ∧ 0<q ∧ u<(p:ℝ)/q ∧ (p:ℝ)/q<v := by
  obtain ⟨r,z,t⟩ := exists_rat_btwn l
  have w := Rat.num_pos.mpr (Rat.cast_pos.mp (a.trans_lt z))
  have e : (r.num.toNat:ℝ)/r.den=(r:ℝ) := by
    rw [Rat.cast_def,←Int.cast_natCast,Int.toNat_of_nonneg w.le]
  exact ⟨_,_,show 0<r.num.toNat by omega,r.den_pos,e.symm ▸ z,e.symm ▸ t⟩

theorem entre (t : 0<q) (a : 0<s) (l : (p:ℝ)/q<(r:ℝ)/s) : p*s<r*q := by
  exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp l

theorem cubierto (a : 0<x) (t : 0<s) (l : (r:ℝ)/s<factor x) : Alcanza x r s := by
  obtain ⟨_,⟨y,i,b,m,z,e,rfl⟩,f⟩ := exists_lt_of_lt_csSup (no_vacio a) l
  have k := pos (fin e)
  rw [razon,div_lt_div_iff₀ (by positivity) (by positivity)] at f
  refine ⟨y,i,m,z,?_⟩
  unfold Cubre
  rw [mul_assoc,mul_assoc,mul_comm s]
  exact_mod_cast f.le

theorem interior (t : 0<q) (a : 0<s) (l : u<(p:ℝ)/q) (d : (r:ℝ)/s<v)
    (g : Banda b p q r s h) : Franja b u v h := by
  obtain ⟨i,w,⟨m,n⟩,S,k,f⟩ := g
  refine ⟨i,w,S,k,?_⟩
  intro y h
  obtain ⟨z,e,r⟩ := f _ h
  refine ⟨z,e,r,l.trans ?_,lt_trans ?_ d⟩
  · rw [inverso,r,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (q:ℝ)]
    exact_mod_cast m
  rw [inverso,r,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (s:ℝ)]
  exact_mod_cast n

theorem llena (a : 0<x) (t : 0≤u) (d : u<v) (w : v≤factor x) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 → Franja b u v h := by
  obtain ⟨p,q,z,g,l,f⟩ := racional t d
  obtain ⟨r,s,_,m,c,e⟩ := racional (t.trans l.le) f
  obtain ⟨A,n,o⟩ := todas z g (entre g m c) (cubierto a m (e.trans_le w))
  exact ⟨A,n,fun b h e' j=> interior g m l e (o b h e' j)⟩

end CodexBIntervalosV

#print axioms CodexBIntervalosV.cubierto
#print axioms CodexBIntervalosV.llena

