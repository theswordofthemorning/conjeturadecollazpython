import CodexBEntornoZona

/- Codex B · Si el centro desemboca en un ciclo, incluso desconocido,
   todas sus copias profundas comparten un certificado de plazos fijos. -/
namespace CodexBEntornoCiclo
open Filter Salidas Reinicios CodexBEntorno CodexBEntornoZona CodexBEntrada
open CodexBFila CodexBDespuesCima CodexBProgresionCopia CodexBMayorParte
variable {a j m i x C : ℕ}

theorem descenso (l : C*3^peso j x<2^j) :
    ∀ᶠ d in cerca, C*iterar j (x+d)<x+d := by
  refine ((dos j).divide.and ((cociente (dos j)).eventually (alto (C*iterar j x)))).mono ?_
  rintro d ⟨w,h⟩
  let t := d/2^j
  have r : d=2^j*t := (Nat.mul_div_cancel' w).symm
  have u := Nat.mul_le_mul_right t l
  rw [Nat.succ_mul] at u
  rw [r,(alzar _ _ _).1]
  change C*iterar j x<t at h
  linarith only [u,h,Nat.zero_le x]

theorem mas_bajo (e : iterar m (iterar a x)=iterar a x)
    (l : 3^peso m (iterar a x)<2^m) (v : a≤i) :
    ∀ᶠ d in cerca, iterar (i+m) (x+d)<iterar i (x+d) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le v
  obtain ⟨g,w⟩ := CodexBFijo.giro e s
  rw [←sumar a s] at g w
  refine (((dos (a+s)).prod (dos m)).divide.and (alto 0)).mono ?_
  rintro d ⟨⟨q,rfl⟩,p⟩
  have t : 0<q := Nat.pos_of_mul_pos_left p
  rw [sumar (a+s) m,mul_assoc,(alzar _ _ _).1,
    mul_left_comm (3^_) (2^m),(alzar _ _ _).1,g,w]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l (by positivity)) _

theorem maximo_temprano (e : iterar m (iterar a x)=iterar a x)
    (l : 3^peso m (iterar a x)<2^m) (K : ℕ) :
    ∀ᶠ d in cerca, ∀ b i, Tope (x+d) K b i → i<a+m := by
  have f : ∀ᶠ d in cerca, ∀ i<K+1, a≤i → iterar (i+m) (x+d)<iterar i (x+d) := by
    apply finitos
    intro i _
    by_cases v : a≤i
    · exact (mas_bajo e l v).mono (fun _ u _=>u)
    exact Eventually.of_forall (fun _ h=>(v h).elim)
  refine f.mono ?_
  rintro d h b i ⟨u,r,t⟩
  by_contra! q
  have g := h (i-m) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega),r] at g
  exact g.not_ge (t (i-m) (by omega))

theorem modelo (p : Admite x) (r : Repite x) :
    ∃ K H, ∀ᶠ d in cerca, Modelo K H (x+d) := by
  have px : 0<x := by have := p.1;omega
  obtain ⟨a,l,s⟩ := r
  obtain ⟨m,e,u⟩ := CodexBFijo.vuelta_doble (BasesPadres.positivo _ _ px)
    (by omega : 0<l+1) s
  obtain ⟨H,o,w⟩ := prefijo px (a+m)
  obtain ⟨K,v⟩ := CodexBPrecioOrbita.cae px (show Repite x from ⟨a,l,s⟩) (2^H)
  have k : 0<K := by
    by_contra! h
    rw [show K=0 by omega,pow_zero] at v
    have : 0<2^H*3^peso 0 x := by positivity
    omega
  refine ⟨K,H,((adm p).and (w.and ((maximo_temprano e (by omega) K).and
    ((descenso v).and (alto (3^(H+H))))))).mono ?_⟩
  rintro d ⟨g,h,t,z,f⟩
  obtain ⟨b,i,j,q⟩ := CodexBDespuesCima.maximo g k
  have c := h i (t b i q).le b q.2.1
  exact despues_de_cima g q (by omega) o c (abajo o c (by omega))

end CodexBEntornoCiclo

#print axioms CodexBEntornoCiclo.descenso
#print axioms CodexBEntornoCiclo.mas_bajo
#print axioms CodexBEntornoCiclo.modelo
