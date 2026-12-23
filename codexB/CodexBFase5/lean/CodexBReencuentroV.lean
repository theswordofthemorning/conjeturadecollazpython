import CodexBCabezaProyectada

/- Codex B · Localización simultánea del nombre común, del récord
   y de la cima par. La misma V admite dos lecturas del camino. -/
namespace CodexBReencuentroV
open Salidas CodexBFranja CodexBParejaFranja CodexBCima CodexBEntrada
open CodexBMarcasComunes CodexBUnionReal CodexBRecorrido CodexBRecordPrecio
open CodexBUvesDisjuntas CodexBVertice CodexBPrimerExceso
variable {m v k N P D j x : ℕ}

def Ambos (m v y : ℕ) :=
  Coincide m v y ∧ ∃ i, J^[i] m=y

theorem finito (p : P%2=0) (q : Fisico P m) (w : Precio P v) :
    ∃ y, cima y=P ∧ Ambos m v y := by
  obtain ⟨y,e,g,i,t,r⟩ := CodexBCabezaProyectada.ambos p q w
  exact ⟨y,e,g,i,(CodexBTramosReales.igual (admisible ⟨_,q⟩) q.2.2.1 r).trans t⟩

theorem franja (p : Par m v) :
    ∃ a, ∀ k≥a, ∃ y, Franja k (cima y) ∧ Ambos m v y := by
  obtain ⟨a,g⟩ := CodexBParejaFranja.todas p
  refine ⟨a,?_⟩
  intro k l
  obtain ⟨P,h,f,w⟩ := g k l
  obtain ⟨y,e,t⟩ := finito (by have := h.2.2;omega) f w
  exact ⟨y,e.symm ▸ h,t⟩

theorem marca (p : 0<x) (r : Record x j) : iterar j x%3=2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.1.ne'
  have h := supera p (by omega : i≤ i+1) (r.2 i (by omega))
  rw [CodexBVisita.paso] at h ⊢
  unfold T at h ⊢
  split_ifs at * <;> omega

theorem simultanea (p : Par m v) :
    ∃ B, ∀ N≥B, ∃ D y, Uve N D ∧ Fisico D m ∧ Precio D v ∧
      Sube y D ∧ Sube D (cima y) ∧ Ambos m v y := by
  obtain ⟨a,d,e⟩ := (CodexBIdentidad.shortcut _ _).mp p.2.2
  have h := CodexBPermanentePrecio.escapa p.2.1
  obtain ⟨B,u⟩ := CodexBFranjaRecord.escala p.2.1.1 (fuga.mpr h)
  obtain ⟨A,g⟩ := desde_minimos p.1 p.2.1 p.2.2
  refine ⟨A+B+2^a*m+2^d*v,?_⟩
  intro N l
  obtain ⟨j,r,q,t⟩ := u N (by omega)
  obtain ⟨f,w,_,s,_⟩ := CodexBUveReal.salida p e r rfl (by omega)
  obtain ⟨x,px,c⟩ := pie (marca p.2.1.1 r)
  obtain ⟨o,b⟩ := correcta (iterar j v)
  obtain ⟨i,_,v',g'⟩ := extiende o r rfl
  have k := orden o
  obtain ⟨y,z,m',⟨n,r',_⟩,b'⟩ := g i ⟨v',by rwa [g']⟩ (by omega)
  have m'' := m'.trans g'
  have h' := (correcta y).1
  rw [m''] at h'
  have eq := pie_unico px.2 z.2 (luego c o) h'
  subst x
  have f' : ¬Repite m := fun t=>fuga.mpr h ((CodexBEntrada.clase p.2.2).mp t)
  exact ⟨_,y,⟨q.le,by omega,s⟩,f,w,c,by rw [m''];exact o,
    ⟨z,⟨_,r'⟩,b'⟩,n,(CodexBCaminoReal.fugaJ (cumple p.1) f' n).trans r'⟩

theorem localiza (p : Par m v) :
    ∃ a, ∀ k≥a, ∃ y, 2^(k+1)≤y+1 ∧ y<2*3^k ∧ Ambos m v y := by
  obtain ⟨a,h⟩ := simultanea p
  refine ⟨a,?_⟩
  intro k l
  obtain ⟨D,y,⟨q,t,_⟩,_,_,s,_,u⟩ := h (3^k)
    (l.trans (Nat.lt_pow_self (by decide : 1<3)).le)
  exact ⟨y,le_of_not_gt (fun m=>q.not_gt (CodexBFranja.tope s m)),
    (orden s).trans_lt t,u⟩

end CodexBReencuentroV

#print axioms CodexBReencuentroV.finito
#print axioms CodexBReencuentroV.franja
#print axioms CodexBReencuentroV.simultanea
#print axioms CodexBReencuentroV.localiza

