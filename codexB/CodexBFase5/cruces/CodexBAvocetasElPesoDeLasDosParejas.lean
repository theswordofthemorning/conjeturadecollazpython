import CodexBAvocetasElRelojMasTemprano

/- Codex B · R778 · Avocetas. En una ventana de K más cuatro pasos, dos citas disjuntas imponen peso a lo sumo 2K más 9. Las cuatro fechas son libres dentro de la ventana. -/
namespace CodexBAvocetasElPesoDeLasDosParejas
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (Temprana avanza paso)
open CodexBAvocetasCotaParaDosParejas (dos)
open CodexBAvocetasUnSoloEmparejamientoLocal (unico)
open Reinicios (peso alzar)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def ancho (K w : ℕ) := 2^K*9*3^w

variable {K w x : ℕ}

theorem tope (t : ancho K w≤4*18^(K+4)) : w≤2*K+9 := by
  by_contra! l
  have f := Nat.pow_le_pow_right (by decide : 0<3) (show 2*K+10≤w by omega)
  have h : 4*18^(K+4)<2^K*9*3^(2*K+10) := by
    have a : 0<(18:ℕ)^K := by positivity
    rw [show (2:ℕ)^K*9*3^(2*K+10)=531441*18^K by
      rw [pow_add,pow_mul,show (18:ℕ)=2*3^2 by decide,mul_pow];ring,pow_add _ K 4]
    omega
  exact h.not_ge ((Nat.mul_le_mul_left (2^K*9) f).trans t)

theorem temprano (l : 0<x) (u : x<ancho K w) (z : Temprana (K+4) (fila x (ancho K w))) :
    w≤2*K+9 := by
  obtain ⟨p,q,r,s,c,t,i,b,j,d,e⟩ := z
  exact tope (dos c (by omega) l u t b d e)

theorem cambia (K w x : ℕ) :
    avanza 1 (fila x (ancho (K+1) w))=fila (T x) (ancho K (w+x%2)) := by
  funext p
  have z : ancho (K+1) w*p=2^1*(ancho K w*p) := by unfold ancho;ring
  rw [avanza,fila,fila,z,(alzar ..).1,iterar,peso,peso,add_zero,iterar,ancho,ancho,pow_add]
  ring

theorem siguiente (l : 0<x) (u : x<ancho (K+1) w) :
    0<T x ∧ T x<ancho K (w+x%2) := by
  rw [show ancho (K+1) w=2*ancho K w by unfold ancho;ring] at u
  rw [show ancho K (w+x%2)=ancho K w*3^(x%2) by unfold ancho;ring]
  unfold T
  split
  next e => rw [e,pow_zero];omega
  next e => rw [show x%2=1 by omega,pow_one];omega

theorem limite (l : 0<x) (u : x<ancho K w) (z : Dos (K+4) (fila x (ancho K w))) :
    w≤2*K+9 := by
  induction K generalizing x w with
  | zero =>
    have c : ancho 0 w%9=0 := by unfold ancho;rw [pow_zero,one_mul];omega
    have t := ((unico l u c).mp z).2
    unfold ancho at t
    rw [pow_zero,one_mul] at t
    by_contra! a
    have := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤w by omega)
    omega
  | succ K ih =>
    rw [show K+1+4=K+4+1 by omega] at z
    rcases paso z with b|b
    · exact temprano l u (by rwa [show K+1+4=K+4+1 by omega])
    rw [cambia] at b
    obtain ⟨d,e⟩ := siguiente l u
    have := ih d e b
    omega

end CodexBAvocetasElPesoDeLasDosParejas
#print axioms CodexBAvocetasElPesoDeLasDosParejas.tope
#print axioms CodexBAvocetasElPesoDeLasDosParejas.temprano
#print axioms CodexBAvocetasElPesoDeLasDosParejas.cambia
#print axioms CodexBAvocetasElPesoDeLasDosParejas.siguiente
#print axioms CodexBAvocetasElPesoDeLasDosParejas.limite
