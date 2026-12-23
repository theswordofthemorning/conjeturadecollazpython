import CodexBPrimeraV

/- Codex B · Los dos orígenes se pueden elegir después de la V,
   de las dos fechas clásicas y de los dos residuos. El último
   descenso deja el vértice sin visitar hasta el encuentro. -/
namespace CodexBVPrescrita
open Reinicios IgualdadIdentitaria CodexBVertice CodexBPrimeraV
open CodexBAlturaClasica CodexBTrazo CodexBRelojMixto CodexBResiduoTrazo
variable {v x y a d e w i m n J K H r s : ℕ}

def Abierta (v : ℕ) := 4<v ∧ impar v%3≠0

def Desde (J K r x : ℕ) := 0<x ∧ x%modulo J K=r

def Ofrece (v J K m n : ℕ) := ∀ r<modulo J K, ∀ s<modulo J K,
    ∃ x y, Desde J K r x ∧ Desde J K s y ∧ Par v x y m n

def alto (v w : ℕ) := 2^(w+2)*(2*v)
def bajo (v w : ℕ) := 2^(w+2)*impar v

theorem derecha (h : EsV v) (t : Trazo d w x (alto v w)) :
    Brazo v (2*v) x (d+w+(w+2)) := by
  unfold alto at t
  refine ⟨baja t,by rw [paso_par (by omega)];omega,?_⟩
  intro i l
  exact (hasta t (by unfold EsV at h;omega : v<2*v) (by omega) l).ne'

theorem izquierda (h : EsV v) (g : 4<v) (t : Trazo d w x (bajo v w)) :
    Brazo v (impar v) x (d+w+(w+2)) := by
  unfold bajo at t
  refine ⟨baja t,by rw [paso_impar (brazos h).1,←(brazos h).2.1],?_⟩
  intro i l
  have u := (brazos h).2.1
  have a : v<4*impar v := by omega
  rw [pow_add,mul_assoc] at t
  rcases le_or_gt i (d+w+w) with q|q
  · exact (hasta t a le_rfl q).ne'
  have r : camino (d+w+w) x=4*impar v := baja t
  rcases (show i=d+w+w+1 ∨ i=d+w+w+2 by omega) with b|b
  · rw [b,camino_mas_uno,r,paso_par (by omega)]
    omega
  rw [b,camino_mas_uno,camino_mas_uno,r,paso_par (n:=4*impar v) (by omega),paso_par (by omega)]
  omega

theorem dos (h : EsV v) (g : Abierta v)
    (p : Trazo d w x (alto v w)) (q : Trazo e w y (bajo v w)) :
    Par v x y (d+w+(w+2)) (e+w+(w+2)) :=
  par h (derecha h p) (izquierda h g.1 q)

theorem universal (h : EsV v) (g : Abierta v)
    (f : ∀ d≥H, Universal J K d w)
    (u : H+2*w+2≤m) (t : H+2*w+2≤n) : Ofrece v J K m n := by
  let d := m-(2*w+2)
  let e := n-(2*w+2)
  intro r a s b
  obtain ⟨x,p,c,l⟩ := f d (by unfold d;omega) r a (alto v w)
    (CodexBPasoTernario.unidad (2*v) (by unfold EsV at h;omega) _)
  obtain ⟨y,q,k,z⟩ := f e (by unfold e;omega) s b (bajo v w)
    (CodexBPasoTernario.unidad (impar v) g.2 _)
  rw [show m=d+w+(w+2) by unfold d;omega,show n=e+w+(w+2) by unfold e;omega]
  exact ⟨x,y,⟨p,c⟩,⟨q,k⟩,dos h g l z⟩

def corte (J K : ℕ) := J+CodexBVentanaTernaria.largo (K+J)+2*(J+1)+2

theorem mixto (h : EsV v) (g : Abierta v)
    (u : corte J K≤m) (t : corte J K≤n) : Ofrece v J K m n :=
  universal h g (w:=J+1) (H:=J+CodexBVentanaTernaria.largo (K+J))
    (fun _ l=>suficiente (n:=0) (by omega)) u t

theorem padres (h : EsV v) (g : Abierta v)
    (u : 239015≤m) (t : 239015≤n) : Ofrece v 16 2 m n :=
  universal h g (w:=18) (H:=238977) (fun _=>CodexBComunes18.dieciocho) u t

end CodexBVPrescrita

#print axioms CodexBVPrescrita.dos
#print axioms CodexBVPrescrita.universal
#print axioms CodexBVPrescrita.mixto
#print axioms CodexBVPrescrita.padres

