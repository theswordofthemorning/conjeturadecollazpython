import CodexBRecortaCita

/- Codex B · Las fechas necesarias para realizar el mínimo.
   Sólo en la fecha de z se distingue el destino. -/
namespace CodexBFechaOptima
open Real Filter Topology Salidas Reinicios CodexBPerfilEncuentro
open CodexBEscalaFechaPeso CodexBCasiEnClase CodexBFechaInevitable
open CodexBVueltaAtajo CodexBMargenMinimo CodexBEscalaCiclo CodexBSignoOptimo
open CodexBRelojCiclico CodexBUmbralEncuentro
open CodexBEntrada (Repite)
noncomputable section
variable {x z h w s : ℕ} {p q δ ε : ℝ}

structure Ley (z : ℕ) (p q : ℝ) : Prop where
  tasa : Tasa z p
  izq : 0≤p
  der : p≤2
  todas : ∀ δ : ℝ, 0<δ → Casi z (Direccion z p q δ)

def Ventana (z : ℕ) (p δ : ℝ) (x : ℕ) :=
  ∃ i j, Optima z x i j ∧ |escala*i-2*log x|≤δ*log x ∧
    |escala*j-(2-p)*log x|≤δ*log x

theorem ciclica (v : 0<z) (t : 0<largo z s) :
    Ley z (razon (H z s) (W z s)) (-razon (H z s) (W z s)) := by
  have b := CodexBCotaCiclo.inferior v t
  have a := CodexBCotaCiclo.superior v s
  have u : 0<(H z s:ℝ)+W z s := by have := divisiones t;positivity
  refine ⟨ciclo v t,?_,?_,fun _ δ=>CodexBSignoOptimo.ciclica
    (a_atajo t) (CodexBRelojCiclico.impares v t) a (by omega) δ⟩
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast a)) u.le
  rw [razon,div_le_iff₀ u]
  linarith only [Nat.cast_nonneg (α:=ℝ) (H z s)]

theorem libre (t : ¬Repite z) : Ley z 2 1 :=
  ⟨fuga_tasa t,by norm_num,le_rfl,fun _ ε=>CodexBSignoOptimo.libre t ε⟩

theorem existe (v : 0<z) : ∃ p q, Ley z p q := by
  by_cases t : Repite z
  · obtain ⟨s,r⟩ := repeticion t
    exact ⟨_,_,ciclica v r⟩
  exact ⟨_,_,libre t⟩

theorem ventana (f : Ley z p q) (a : 0<δ) : Casi z (Ventana z p δ) := by
  obtain ⟨r,g⟩ := CodexBRecortaCita.corte z
  have b : 0<δ/4 := by linarith
  apply ((ambas z b).y (f.todas _ b)).desde
  filter_upwards [(sube b).eventually (eventually_ge_atTop (escala*r))] with n t
  rintro _ ⟨⟨y,⟨d,e,h,k,l,_⟩⟩,u⟩
  obtain ⟨i,j,c,v⟩ := g n d e h
  have m := y i j c.1
  have w := abs_le.mp (u i j c).1
  rw [tiempo,mul_sub] at w
  have D := mul_nonneg a.le (log_natCast_nonneg n)
  have L := mul_le_mul_of_nonneg_right f.der (log_natCast_nonneg n)
  have X : escala*i≤(2+3*(δ/4))*log n := by
    rcases v with v|v
    · have V := mul_le_mul_of_nonneg_left (show (i:ℝ)≤d+r by exact_mod_cast v)
        CodexBEscalaFechaPeso.pos.le
      linarith only [V,k,t,D]
    have V := mul_le_mul_of_nonneg_left (show (j:ℝ)≤e+r by exact_mod_cast v)
      CodexBEscalaFechaPeso.pos.le
    linarith only [V,l,t,w,L]
  refine ⟨i,j,c,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [X,D,m,w]

theorem cabe (f : Ley z p q) (a : 0<δ) :
    Casi z (fun n=>∃ i j, Optima z n i j ∧ escala*i≤(2+δ)*log n ∧
      escala*j≤(2+δ)*log n) := by
  apply (ventana f a).para
  rintro n _ ⟨i,j,c,r,t⟩
  have l := mul_nonneg f.izq (log_natCast_nonneg n)
  exact ⟨i,j,c,by linarith only [(abs_le.mp r).2],by linarith only [l,(abs_le.mp t).2]⟩

end
end CodexBFechaOptima
#print axioms CodexBFechaOptima.ciclica
#print axioms CodexBFechaOptima.existe
#print axioms CodexBFechaOptima.ventana
#print axioms CodexBFechaOptima.cabe
