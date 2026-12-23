import CodexBAislamientoJ
import CodexBVueltasAfines

/- Codex B · La misma regla de centros para J y L. Todo modelo
   finito certificado permite comparar las tres reglas a la vez
   durante el recorrido entero. -/
namespace CodexBTresReglas
open Filter Salidas CodexBEntorno CodexBCima CodexBFila CodexBLimiteL
open CodexBFlechaAfin CodexBRecorrido CodexBUnionReal CodexBPredecesores
open CodexBProgresionCopia CodexBPrimerExceso CodexBBajada CodexBArbolCima
open CodexBCierreCima CodexBPeriodoPrecio CodexBMarcasAltura
variable {x b d K H N i y : ℕ}

def Tres (x : ℕ) :=
  Vuelve x ∧ ∀ i, J^[i] x=L^[i] x ∧ L^[i] x=limite^[i] x

theorem coincide (p : Admite x) (i : ℕ) :
    ∀ᶠ d in cerca, J^[i] (x+d)=L^[i] (x+d) := by
  induction i with
  | zero => exact .of_forall (fun _=>rfl)
  | succ i ih =>
    refine (ih.and ((iterada x i).vecindad (P:=fun z=>J z=L z)
      (CodexBAislamientoJ.coincide (conserva p i).1))).mono ?_
    rintro d ⟨e,t⟩
    rw [Function.iterate_succ_apply',e,Function.iterate_succ_apply']
    exact t

theorem tramo (p : Admite x) (N : ℕ) :
    ∀ᶠ d in cerca, ∀ i≤N,
      J^[i] (x+d)=L^[i] (x+d) ∧ L^[i] (x+d)=limite^[i] (x+d) := by
  exact ((finitos (N+1) (fun i _=>coincide p i)).and
    (CodexBCoincidenciaLocal.dos_reglas x N)).mono
      (fun _ u i l=>⟨u.1 i (by omega),u.2 _ l⟩)

theorem ley (p : Admite x) (i : ℕ) : Afin (J^[i]) x (limite^[i] x) := by
  obtain ⟨a,b,l,r,g,h⟩ := iterada x i
  obtain ⟨k,v⟩ := entorno.mp (coincide p i)
  obtain ⟨n,m,f⟩ := g
  refine ⟨a*6^k,b*6^k,l.prod (seis _),r.prod (seis _),
    ⟨n,m,fun t=>by rw [mul_assoc,mul_assoc];exact f _⟩,?_⟩
  intro t q
  rw [mul_assoc,mul_assoc,v _ (Nat.mul_pos l.pos (by positivity))
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),h _ (by positivity)]

theorem toda (p : Admite x) (r : Regresa x) : ∀ᶠ d in cerca, Tres (x+d) := by
  obtain ⟨j,w⟩ := CodexBPeriodoPrecio.existe r
  refine ((tramo p j).and (regreso p w.2.1)).mono ?_
  rintro d ⟨g,f⟩
  have u := (g j le_rfl).1.trans f
  have v := (g j le_rfl).2.symm.trans f
  have l := w.1
  refine ⟨⟨j-1,by rw [Nat.sub_add_cancel (by omega : 1≤j)];exact f⟩,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i j with e|e
    · exact g _ e.le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [add_comm,Function.iterate_add_apply,u,Function.iterate_add_apply,f,
      Function.iterate_add_apply,v]
    exact ih k (by omega)

theorem baja (p : Admite x) (u : Cierra b x) (g : Baja b d) (i : ℕ) :
    J^[i] x=L^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    obtain ⟨_,s,h⟩ := dentro u p i
    have q := (pasos p i).1
    rcases h.eq_or_lt with t|t
    · by_contra e
      have r := (dentro u p (i+1)).2.1
      rw [Function.iterate_succ_apply'] at r
      obtain ⟨n,z,_⟩ := hasta s
      have a := (CodexBAislamientoJ.encierra q e (n+d)).1
      rw [sumar,z] at a
      exact (g.2 _ r).not_ge a
    exact CodexBTramosReales.con_salida q (by omega) s

theorem modelo (w : Modelo K H x) : Tres x := by
  obtain ⟨v,_,h⟩ := CodexBVueltasAfines.afines w
  obtain ⟨p,_,b,i,_,_,_,e,g⟩ := w
  have t := CodexBBajada.cierra g (fin e) (interior e p g)
  refine ⟨v,fun j=>⟨baja p t g _,?_⟩⟩
  obtain ⟨a,_,_,_,f⟩ := h j
  exact (CodexBRectaFisica.origen (by unfold Modulo;positivity : 0<Modulo K H)
    (v:=a) (fun k=>(f k).1)).symm

end CodexBTresReglas

#print axioms CodexBTresReglas.tramo
#print axioms CodexBTresReglas.ley
#print axioms CodexBTresReglas.toda
#print axioms CodexBTresReglas.modelo

