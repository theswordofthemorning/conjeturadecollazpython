import CodexBReencuentroV

/- Codex B · Si J difiere de L, toda la órbita de T del pie
   está entre el mínimo retirado y la primera cima. Ningún centro
   positivo admite esa situación en copias arbitrariamente precisas. -/
namespace CodexBAislamientoJ
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBFila
open CodexBFlechaAfin CodexBRecorrido CodexBUnionReal CodexBCambiosCiclo
open CodexBFronteraCiclo CodexBComponente CodexBPrimerExceso
open CodexBEntrada CodexBPrecioOrbita CodexBLimiteL IgualdadIdentitaria
variable {i j x y C b : ℕ} {F : ℕ → ℕ}

theorem encierra (p : Admite x) (h : J x≠L x) (i : ℕ) :
    L x≤ iterar i x ∧ iterar i x≤CodexBCima.cima x := by
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show CodexBCima.cima x≠0 by have := (es_cima p.1).1;omega)
  have q := (cambia p e).mp h
  have u := (frontera.mp q).1
  have v : Cabe (b+1) x := by
    apply transmite u.2.1
    have k := mismo_techo p e
    exact (CodexBComponenteAbierta.comun (CodexBFronteraCiclo.cima q).2.1 k.2
      (CodexBFronteraCiclo.cima q).2.2.1 k.1).abre (Nat.le_succ _)
  have w := identicos_trans (identicos_symm (CodexBRecorrido.mismo p)) (QuinceMenos.adelante i x)
  rw [e]
  exact ⟨u.2.2 _ (BasesPadres.positivo _ _ (by have := p.1;omega)) w
    (fun k=>by rw [←sumar];exact v _),v i⟩

theorem inferior (h : Afin F x y) :
    ∃ C, 0<C ∧ ∀ᶠ d in cerca, x+d≤C*F (x+d) := by
  obtain ⟨a,b,p,q,_,w⟩ := h
  refine ⟨x+a,by have := p.pos;omega,multiples p ?_⟩
  intro t l
  have v : t≤y+b*t := (Nat.le_mul_of_pos_left _ q.pos).trans (Nat.le_add_left _ _)
  rw [w _ l,add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (l.trans_le v)) (Nat.mul_le_mul_left _ v)

theorem cae (u : C*3^peso j x<2^j) :
    ∀ᶠ d in cerca, C*iterar j (x+d)<x+d := by
  refine ((dos j).divide.and ((cociente (dos j)).eventually (alto (C*iterar j x)))).mono ?_
  rintro d ⟨w,h⟩
  let t := d/2^j
  have r : d=2^j*t := (Nat.mul_div_cancel' w).symm
  have m := Nat.mul_le_mul_right t u
  rw [Nat.succ_mul] at m
  change C*iterar j x<t at h
  rw [r,(alzar _ _ _).1,mul_add,←mul_assoc C]
  omega

theorem sale (p : Admite x) :
    ∃ j, ∀ᶠ d in cerca, iterar j (x+d)<L (x+d) ∨
      CodexBCima.cima (x+d)< iterar j (x+d) := by
  have u : 0<x := by have := p.1;omega
  by_cases h : Repite x
  · obtain ⟨C,_,q⟩ := inferior (ley p)
    obtain ⟨j,g⟩ := CodexBPrecioOrbita.cae u h C
    refine ⟨j,(q.and (cae g)).mono ?_⟩
    rintro d ⟨a,t⟩
    exact .inl (Nat.lt_of_mul_lt_mul_left (t.trans_le a))
  obtain ⟨C,_,q⟩ := CodexBCimaAfin.acotada (CodexBCimaAfin.cima_afin x)
  obtain ⟨j,g⟩ := sube u (fuga.mp h) C
  refine ⟨j,(q.and (CodexBPermanentePrecio.superacion (g j le_rfl))).mono ?_⟩
  exact fun _ w=>.inr (w.1.trans_lt w.2)

theorem coincide (p : Admite x) : ∀ᶠ d in cerca, J (x+d)=L (x+d) := by
  obtain ⟨j,h⟩ := sale p
  refine (h.and (CodexBEntornoZona.adm p)).mono ?_
  rintro d ⟨g,q⟩
  by_contra f
  have := encierra q f j
  omega

end CodexBAislamientoJ

#print axioms CodexBAislamientoJ.encierra
#print axioms CodexBAislamientoJ.sale
#print axioms CodexBAislamientoJ.coincide

