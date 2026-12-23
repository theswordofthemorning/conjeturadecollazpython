import CodexBImparFijo

/- Codex B · Al reservar un impar más en el brazo par, los dos
   caminos llegan al vértice con el mismo gasto de impares. En el
   mapa T se reúnen un paso clásico después, en la mitad de la V. -/
namespace CodexBParEquilibrado
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto CodexBTrazo
open CodexBVPrescrita CodexBVertice CodexBPrimeraV CodexBAlturaClasica
open IgualdadIdentitaria
variable {d e w x y J K v r s H : ℕ}

def fecha (d w : ℕ) := d+2*w+5
def rama (d w : ℕ) := d+w+5

def Rutas (v d e w x y : ℕ) :=
  Trazo d (w+1) x (2^(w+3)*(2*v)) ∧
  Trazo (e+1) w y (2^(w+3)*impar v)

def Encuentro (v d e w x y : ℕ) :=
  Par v x y (fecha d w-1) (fecha e w-1) ∧
  Trazo (rama d w) (w+1) x (v/2) ∧ Trazo (rama e w) (w+1) y (v/2)

theorem brazo (t : Trazo (e+1) w y (2^(w+3)*impar v)) :
    Trazo (e+2) w y (bajo v w) := by
  have f := junta t ((nulo 1 (x:=2^(w+3)*impar v) (y:=bajo v w)).mpr (by
    rw [show w+3=w+2+1 by omega,pow_succ',mul_assoc];rfl))
  exact f

theorem clasico (h : EsV v) (g : Abierta v) (t : Rutas v d e w x y) :
    Par v x y (fecha d w-1) (fecha e w-1) := by
  rw [show fecha d w-1=d+(w+1)+(w+1+2) by unfold fecha;omega,
    show fecha e w-1=e+2+w+(w+2) by unfold fecha;omega]
  exact par h (derecha h t.1) (izquierda h g.1 (brazo t.2))

theorem juntos (h : EsV v) (g : Abierta v) (t : Rutas v d e w x y) :
    Encuentro v d e w x y := by
  refine ⟨clasico h g t,?_,?_⟩
  · have r : 2^(w+3)*(2*v)=2^(w+5)*(v/2) := by
      rw [show w+5=w+3+2 by omega,pow_add 2 (w+3) 2,mul_assoc (2^(w+3)) (2^2)]
      exact congrArg (fun z=>2^(w+3)*z) (by unfold EsV at h;norm_num;omega)
    have f := junta t.1 ((nulo (w+5)).mpr r)
    rw [show rama d w=d+(w+5) by unfold rama;omega]
    exact f
  have a := junta t.2 ((nulo (w+3) (y:=impar v)).mpr rfl)
  have b : Trazo 1 1 (impar v) (v/2) :=
    ⟨(brazos h).2.2.1,by simp only [peso,add_zero];exact (brazos h).1⟩
  rw [show rama e w=e+1+(w+3)+1 by unfold rama;omega]
  exact junta a b

theorem aumenta (g : Universal J K d w) : Universal J K (d+4) (w+1) := by
  intro r l y p
  obtain ⟨a,u,t⟩ := cuatro p
  obtain ⟨x,q,v,h⟩ := g r l a u
  exact ⟨x,q,v,junta h t⟩

theorem elige (h : EsV v) (g : Abierta v)
    (f : ∀ d≥H, Universal J K d w)
    (p : H+4≤d) (q : H+4≤e)
    (l : r<modulo J K) (k : s<modulo J K) :
    ∃ x y, Desde J K r x ∧ Desde J K s y ∧ Rutas v d e w x y := by
  have a := aumenta (f (d-4) (by omega))
  rw [Nat.sub_add_cancel (by omega : 4≤d)] at a
  obtain ⟨x,b,c,m⟩ := a r l _ (CodexBPasoTernario.unidad (2*v) (by unfold EsV at h;omega) (w+3))
  obtain ⟨y,i,j,n⟩ := f (e+1) (by omega) s k _ (CodexBPasoTernario.unidad _ g.2 (w+3))
  exact ⟨x,y,⟨b,c⟩,⟨i,j⟩,m,n⟩

end CodexBParEquilibrado

#print axioms CodexBParEquilibrado.clasico
#print axioms CodexBParEquilibrado.juntos
#print axioms CodexBParEquilibrado.aumenta
#print axioms CodexBParEquilibrado.elige

