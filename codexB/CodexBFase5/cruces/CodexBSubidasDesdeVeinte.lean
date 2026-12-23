import CodexBCadaValleDesdeTodos

/- Codex B · R212. Los cinco valles con final 6 módulo 8
   descienden con su primer puente. En los otros veinte se
   puede salir de una progresión a una con paso potencia de 3
   por una racha ascendente de a lo sumo tres sustituciones. -/
namespace CodexBSubidasDesdeVeinte
open CodexBAntesDeDosImpares (sigue)
open CodexBVallesYAltos (Valle Alto Sube minimo)
open CodexBCancelaLaSubida (normal subiendo fija representante)
open CodexBInicioDeUnaSubida (Entra)
open CodexBDocePuentes (Puente)
open CodexBCincoEntradasAValles (mismo levanta)
open CodexBCuatroFormulasParaTodos (dos cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b r s t u v k m n H B K : ℕ}
set_option maxHeartbeats 2000000

def Abierto (r : ℕ) := Valle r ∧ r%8≠6
instance (r : ℕ) : Decidable (Abierto r) := by unfold Abierto;infer_instance

theorem veinte : ((Finset.range 72).filter Abierto).card=20 := by decide +kernel

theorem seis (h : Valle a) (e : a%8=6) :
    ∃ r, Puente a r ∧ r<a ∧ 32*r≤27*a+6 := by
  obtain ⟨t,rfl⟩ := (show ∃ t, a=2*t from ⟨a/2,by omega⟩)
  have p : Alto (3*t) := by unfold Alto Entra Sube;omega
  have u : normal (3*t)=2*t := (levanta 1 t (by omega)).trans (fija h)
  have k : 16*sigue (3*t)≤9*(3*t)+3 := by
    rcases cuatro (by omega : 0<3*t) with g|⟨_,g⟩|⟨j,_⟩
    · rcases g with ⟨_,v,_⟩|⟨_,v,_⟩ <;> omega
    · exact g
    omega
  have b := (representante (sigue (3*t))).1
  exact ⟨_,⟨_,p,u,rfl⟩,by omega,by omega⟩

def Libre (a H B K : ℕ) :=
  ∃ x t, ∀ j, let z := x+3^t*j; B<normal z ∧ normal z≡a [MOD 72*3^H] ∧ 2^K*normal z≤z

def Molde (a A b c d e : ℕ) :=
  Nat.Coprime A 3 ∧ 0<A ∧ a%8=e ∧
  ∀ j, let r := 8*(A*j+b)+e
       0<r → normal (3^c*j+d)=normal r

theorem molde (p : Abierto a) : ∃ A b c d e, Molde a A b c d e := by
  have u := p.1.2
  have v := p.2
  unfold Sube at u
  rcases (show a%8=0 ∨ a%8=2 ∨ a%8=4 ∨ a%8=7 by omega) with h|h|h|h
  · refine ⟨1,0,3,0,0,by decide,by decide,h,fun j r=>?_⟩
    dsimp at *
    simpa using levanta 3 j (by omega)
  · refine ⟨2,1,3,17,2,by decide,by decide,h,fun j _=>?_⟩
    have w := levanta 1 (8*j+5) (by omega)
    have y : normal (27*j+17)=normal (3*(8*j+5)) :=
      mismo (by omega) (.inr ⟨3*j+1,by omega,by omega⟩)
    rw [show 8*(2*j+1)+2=2^1*(8*j+5) by omega,←w]
    exact y
  · refine ⟨4,3,4,71,4,by decide,by decide,h,fun j _=>?_⟩
    have w := levanta 2 (8*j+7) (by omega)
    have y : normal (81*j+71)=normal (9*(8*j+7)) :=
      mismo (by omega) (.inr ⟨9*j+7,by omega,by omega⟩)
    rw [show 8*(4*j+3)+4=2^2*(8*j+7) by omega,←w]
    exact y
  refine ⟨1,0,2,8,7,by decide,by decide,h,fun j _=>?_⟩
  exact mismo (by omega) (.inr ⟨j,by omega,by omega⟩)

theorem normaliza (p : Valle a) (u : r≡a [MOD 72*3^H]) : normal r=r := by
  have q := u.of_dvd (dvd_mul_right 72 (3^H))
  exact fija ((CodexBVallesYAltos.periodo r).1.mpr (by
    rw [show r%72=a%72 from q]
    exact (CodexBVallesYAltos.periodo a).1.mp p))

theorem base (p : Abierto a) (H B : ℕ) : Libre a H B 0 := by
  obtain ⟨A,b,c,d,e,g,h,f,w⟩ := molde p
  let M := 3^(H+2)
  have m : 0<M := by unfold M;positivity
  obtain ⟨y,_,t⟩ := CodexBDosOrdenesUnPeso.fija m (g.pow_right _) b (a/8)
  let j₀ := y+M*(B+1)
  refine ⟨3^c*j₀+d,c+(H+2),fun i=>?_⟩
  let j := j₀+M*i
  let r := 8*(A*j+b)+e
  have l : B<r := by
    have := Nat.le_mul_of_pos_left (B+1) m
    have := Nat.le_mul_of_pos_left j h
    unfold r j j₀ at *
    omega
  have k : r≡a [MOD 72*3^H] := by
    have v : j≡y [MOD M] := by
      unfold j j₀ Nat.ModEq
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
    have z := ((((v.mul_left A).add_right b).trans t).mul_left' 8).add_right e
    rw [show 8*(a/8)+e=a by omega,show 8*M=72*3^H by unfold M;ring] at z
    exact z
  have s : (3^c*j₀+d)+3^(c+(H+2))*i=3^c*j+d := by
    unfold j M;rw [pow_add];ring
  dsimp only
  rw [s,w j (show 0<r by omega),normaliza p.1 k]
  have t₀ := (representante (3^c*j+d)).1
  rw [w j (show 0<r by omega),normaliza p.1 k] at t₀
  exact ⟨l,k,by simpa using t₀⟩

end CodexBSubidasDesdeVeinte
#print axioms CodexBSubidasDesdeVeinte.veinte
#print axioms CodexBSubidasDesdeVeinte.seis
#print axioms CodexBSubidasDesdeVeinte.molde
#print axioms CodexBSubidasDesdeVeinte.base
