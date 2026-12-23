import CodexBCasiEnClase

/- Codex B · Perfil común a toda clase al dejar crecer sólo un extremo.
   Para casi todo viajero de la clase existe una cita con diferencias
   de fecha y de peso asintóticas a 2L y L, L = log x / log(4/3). -/
namespace CodexBPerfilEncuentro
open CodexBClaseComun CodexBCasiEnClase CodexBUmbralEncuentro CodexBEscalaFechaPeso
open Salidas Reinicios Real Filter Topology
noncomputable section
variable {x z : ℕ} {δ ε : ℝ}

def tiempo (d e : ℕ) := (d:ℝ)-e
def impares (x z d e : ℕ) := (peso d x:ℝ)-peso e z

def Perfil (z : ℕ) (δ : ℝ) (x : ℕ) :=
  ∃ d e, iterar d x=iterar e z ∧
    |escala*tiempo d e-2*log x|≤δ*log x ∧
    |escala*impares x z d e-log x|≤δ*log x

theorem ajuste {D a b y : ℝ} (u : |escala*D-y|≤14*ε) (p : 0≤a) (q : a≤ε)
    (r : 0≤b) (s : b≤ε) : |escala*(D+a-b)-y|≤16*ε := by
  have l := abs_le.mp u
  have x := mul_nonneg CodexBEscalaFechaPeso.pos.le p
  have w := mul_nonneg CodexBEscalaFechaPeso.pos.le r
  have v := mul_le_mul_of_nonneg_right corta p
  have j := mul_le_mul_of_nonneg_right corta r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem construye (v : 0<ε) (g : 928≤ε*log x) (h : Buena z ε x)
    (p : Clase z x) : Perfil z (16*ε) x := by
  obtain ⟨d,_,b,t,r⟩ := resuelve v g h
  have a : Clase z (iterar d x) := IgualdadIdentitaria.identicos_trans
    ((CodexBIdentidad.shortcut _ _).mpr ⟨0,d,rfl⟩) p
  obtain ⟨i,j,e,u,w⟩ := (antes b).2 a
  have f := (show (peso i (iterar d x):ℝ) ≤ i from by exact_mod_cast CodexBTrazo.cota i (iterar d x)).trans u
  have k := (show (peso j z:ℝ)≤j from by exact_mod_cast CodexBTrazo.cota j _).trans w
  refine ⟨d+i,j,by rw [sumar,e],?_,?_⟩
  · rw [tiempo,Nat.cast_add,mul_assoc 16]
    exact ajuste t (Nat.cast_nonneg _) u (Nat.cast_nonneg _) w
  rw [impares,Cota.sumaPeso,Nat.cast_add,mul_assoc 16]
  exact ajuste r (Nat.cast_nonneg _) f (Nat.cast_nonneg _) k

theorem perfil (z : ℕ) (v : 0<δ) : Casi z (Perfil z δ) := by
  let ε := δ/16
  have p : 0<ε := by unfold ε;positivity
  have t : Casi z (Buena z ε) :=
    CodexBDensidadCero.menor (complemento (densidad z p)) (fun _ h=>h.2)
  apply t.desde
  filter_upwards [(sube p).eventually (eventually_ge_atTop 928)] with n b
  intro u h
  have q := construye p b h u
  rwa [show 16*ε=δ by unfold ε;ring] at q

end
end CodexBPerfilEncuentro
#print axioms CodexBPerfilEncuentro.construye
#print axioms CodexBPerfilEncuentro.perfil
