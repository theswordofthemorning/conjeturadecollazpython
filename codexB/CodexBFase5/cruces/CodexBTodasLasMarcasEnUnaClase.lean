import CodexBElPrecioDeLosRelojes

/- Codex B · R261. Se puede trabajar dentro de cualquier
   clase identitaria. Los sitios observados pueden estar
   por encima de un umbral y proceder de una progresión
   fija tras un plazo mínimo también prefijado. -/
namespace CodexBTodasLasMarcasEnUnaClase
open Salidas (iterar sumar)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo cotas mantiene avanza)
open CodexBMismoViajeEnCincoLetras (entrada entra)
open CodexBUltimoTipoSuficiente (Filas exacta)
open CodexBCualquierProgresion (alcanza)
open CodexBGruposDeCodigo (Densa)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {r M H z w x i N : ℕ} {F : ℕ → Prop}
set_option maxHeartbeats 1400000

def Zona (r M H z x : ℕ) :=
  H<x ∧ Identicos x z ∧ ∃ t j, H<t ∧ H<j ∧ iterar j (r+M*t)=x

theorem alto (h : 2^(4*N)*H<x) (t : i≤N) : H<U^[i] x := by
  have k := BasesPadres.cota (tiempo x i) x
  rw [avanza] at k
  by_contra! a
  have g := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
    (show tiempo x i≤4*N by have := (cotas x i).2;omega)) a
  exact h.not_ge ((Nat.le_mul_of_pos_left x
    (show 0<3^Reinicios.peso (tiempo x i) x by positivity)).trans (k.trans g))

theorem imita (p : Sitio w) (l : 0<z) (n H : ℕ) :
    ∃ x, Sitio x ∧ H<x ∧ Filas w x n ∧ Identicos x z := by
  obtain ⟨u,v⟩ := entra l
  have f : entrada z%3≠0 := by unfold Sitio at u;omega
  obtain ⟨k,j,t,_,e⟩ := alcanza (show 0<9*2^tiempo w n by positivity) f w H 0
  let x := w+9*2^tiempo w n*k
  have a : w ≡ x [MOD 9*2^tiempo w n] := Eq.symm (Nat.add_mul_mod_self_left ..)
  have b : Sitio x := by rw [Sitio,←show w%9=x%9 from a.of_mul_right _];exact p
  have c : Identicos x (entrada z) := (CodexBIdentidad.shortcut ..).mpr ⟨j,0,by rw [iterar];exact e⟩
  have k' := Nat.le_mul_of_pos_left k (show 0<9*2^tiempo w n by positivity)
  exact ⟨x,b,by unfold x;omega,(exacta p b).mpr a,identicos_trans c (identicos_symm v)⟩

theorem llena (m : 0<M) (l : 0<z) (r H : ℕ) : Densa (Zona r M H z) := by
  intro w p n N
  obtain ⟨x,q,h,b,c⟩ := imita p l n (2^(4*N)*H)
  have f : x%3≠0 := by unfold Sitio at q;omega
  obtain ⟨t,j,k,g,e⟩ := alcanza m f r H H
  refine ⟨x,q,b,fun i a=>⟨alto h a,
    identicos_trans (identicos_symm (CodexBCincoPosiciones.mismo x i)) c,
    t,j+tiempo x i,k,by omega,?_⟩⟩
  rw [sumar,e,avanza]

theorem dos (p : Densa F) (b : ℕ) : Densa (fun x=>F x ∧ F (U^[b] x)) := by
  intro w q n N
  obtain ⟨x,r,h,f⟩ := p q n (b+N)
  refine ⟨x,r,h,fun i t=>⟨f _ (by omega),?_⟩⟩
  rw [←Function.iterate_add_apply]
  exact f _ (by omega)

end CodexBTodasLasMarcasEnUnaClase
#print axioms CodexBTodasLasMarcasEnUnaClase.alto
#print axioms CodexBTodasLasMarcasEnUnaClase.imita
#print axioms CodexBTodasLasMarcasEnUnaClase.llena
#print axioms CodexBTodasLasMarcasEnUnaClase.dos

