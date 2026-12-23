import CodexBSufijoDeCinco

/- Codex B · Reducción de un cruce a dos brazos de tiempo acotado.
   Cada unidad vale catorce pasos del atajo T. -/
namespace CodexBRelojesDeRama
open CodexBTextoDeUves CodexBRutaAbierta CodexBCincoUnidades CodexBSufijoDeCinco
open CodexBPrevioDeV CodexBBifurcacionInversa CodexBDosExcepciones
open CodexBLecturaUnica Pieza CodexBNudoCorto
variable {x y z a b n m i j r s t u : ℕ} {d e : Pieza}

def Cota (i j : ℕ) := ((i≤7 ∧ j≤2) ∨ (i≤2 ∧ j≤9)) ∧ i≤j+5 ∧ j ≤ i+7
def Testigo (x : ℕ) := ∃ y z i j, y<x ∧ Cota i j ∧ Ruta x z i ∧ Ruta y z j
def DecideMenor (x y : ℕ) := (y<x → Testigo x) ∧ (x<y → Testigo y)

theorem simetria (p : DecideMenor x y) : DecideMenor y x := ⟨p.2,p.1⟩

theorem directo (p : Ruta x y n) : DecideMenor x y := by
  have h := (sube p).1
  refine ⟨fun l=>(l.not_ge h).elim,fun l=>?_⟩
  rcases CodexBRutaAbierta.ultima p with e|⟨d,z,m,_,a,_⟩
  · omega
  exact ⟨z,y,0,paso d,orden a,by unfold Cota;have := ancho d;omega,quieta _,CodexBRutaAbierta.una a⟩

theorem margen (h : Ruta x a n) (p : Ruta a z i) (q : Ruta y z j)
    (l : i=j+1) (k : j≤2) (b : cerca a y) : DecideMenor x y := by
  constructor
  · intro t
    have e : n<5 := lt_of_not_ge (fun f=>t.not_ge (suficiencia h f b).le)
    exact ⟨y,z,n+i,j,t,by unfold Cota;omega,une h p,q⟩
  intro t
  by_cases e : 5≤n
  · obtain ⟨w,u,v,_,f,g,d,_⟩ := sufijo h e
    exact ⟨w,z,j,v+i,suficiencia f g b,by unfold Cota;omega,q,une f p⟩
  exact ⟨x,z,j,n+i,t,by unfold Cota;omega,q,une h p⟩

theorem cruce (h : Ruta x a n) (p : Nudo r s a z) (f : entera (dos r s))
    (g : Ruta y b m) (q : Cita t u 14 b z) : DecideMenor x y := by
  have i : u=s := q.2.1.2.symm.trans p.2.1.2
  subst u
  have l : Ruta a z 2 := CodexBRutaAbierta.una (d:=dos r s) p
  have k : Ruta b z 1 := CodexBRutaAbierta.una (d:=Pieza.una t s) q
  rcases CodexBRutaAbierta.ultima g with e|⟨d,w,v,_,c,o,_⟩
  · obtain ⟨rfl,_⟩ := e
    exact margen h l k (by decide) (by decide) (CodexBCincoUnidades.simple p q)
  obtain ⟨j,nx⟩ := separa p f q c
  obtain ⟨rfl,_⟩ := vacia h nx
  have m0 := CodexBPrevioDeV.segunda p f q ⟨d,w,c⟩
  have a0 : cerca w x := by
    cases d with
    | una _ _ => rw [paso] at j;omega
    | dos _ _ => exact doble p.1 m0 c
  exact simetria (margen o (une (CodexBRutaAbierta.una c) k) l (by omega) (by decide) a0)

end CodexBRelojesDeRama
#print axioms CodexBRelojesDeRama.directo
#print axioms CodexBRelojesDeRama.margen
#print axioms CodexBRelojesDeRama.cruce
